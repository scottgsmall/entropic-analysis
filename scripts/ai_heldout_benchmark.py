#!/usr/bin/env python3
"""Deterministic held-out evaluation harness for task-weighted utility per logical cost.

EVIDENCE LABEL: SMOKE TEST ONLY. The built-in arithmetic demonstration dataset is a
tiny synthetic dataset that exercises the harness plumbing (splits, frozen weights,
baselines, op counters, intervals, hashes, Pareto output). It is NOT evidence about
real AI systems. Real evaluation requires an external JSONL dataset and real
hardware measurements; both remain external to this repository.

What this harness provides
--------------------------
* Group-disjoint train/validation/test splits (whole groups assigned to exactly
  one split), deterministic for a fixed seed.
* Frozen utility weights: per-label weights computed from the TRAIN split only
  (or supplied explicitly), then applied unchanged to validation and test.
* Baselines: constant predictor, train-majority predictor, and a fixed-seed
  random predictor, plus a nearest-centroid predictor for numeric features.
* Logical operation counters (FLOPs / memory reads / memory writes) with exact,
  hand-computable counting rules; `run_self_checks` validates them on tiny
  hand-computed cases. These are logical counts, NOT hardware measurements.
* Aggregate-cost efficiency: weighted utility divided by the scalar sum of
  train + inference logical operation counts.
* Paired bootstrap confidence intervals (fixed seed) for utility differences on
  the test split, and Wilson score intervals for accuracy.
* SHA-256 dataset and split hashes, and a componentwise Pareto frontier over
  (utility, flops, reads, writes).

External dataset format (JSONL, one JSON object per line)
---------------------------------------------------------
    {"row_id": "r1", "group": "g7", "features": [1.0, 2.0], "label": "pos"}

`row_id` is optional (defaults to the line number); `features` is optional and
may be empty (only the nearest-centroid predictor needs numeric features).
Rows sharing a `group` are never split across train/validation/test.

Usage
-----
    scripts/.venv/bin/python scripts/ai_heldout_benchmark.py               # demo smoke test
    scripts/.venv/bin/python scripts/ai_heldout_benchmark.py --dataset data.jsonl
    scripts/.venv/bin/python scripts/test_ai_heldout_benchmark.py          # unit tests
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "results" / "ai_heldout_benchmark.txt"

EVIDENCE_LABEL = (
    "HARNESS SMOKE TEST ONLY - NOT evidence about real AI systems. The built-in "
    "dataset is synthetic; external results depend on the supplied data. Logical "
    "operation counts are not hardware measurements. Real dataset and hardware "
    "measurement remain external."
)
EXTERNAL_DATASET_DESC = (
    "external JSONL (local path and filename omitted for privacy; "
    "content SHA-256 below)"
)

SPLITS = ("train", "validation", "test")


# ---------------------------------------------------------------------------
# Logical operation counters
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class OpCounts:
    """Logical operation counts for one fit or one prediction.

    Counting rules are exact and hardware-independent; see each predictor's
    docstring. `total` is the scalar aggregate used for efficiency scores.
    """

    flops: int = 0
    memory_reads: int = 0
    memory_writes: int = 0

    def __add__(self, other: "OpCounts") -> "OpCounts":
        return OpCounts(
            self.flops + other.flops,
            self.memory_reads + other.memory_reads,
            self.memory_writes + other.memory_writes,
        )

    def total(self) -> int:
        return self.flops + self.memory_reads + self.memory_writes

    def as_tuple(self) -> tuple[int, int, int]:
        return (self.flops, self.memory_reads, self.memory_writes)


# ---------------------------------------------------------------------------
# Dataset rows, loading, hashing
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Row:
    row_id: str
    group: str
    features: tuple[float, ...]
    label: str


def load_jsonl(path: Path) -> list[Row]:
    """Load an external JSONL dataset (see module docstring for the schema)."""
    rows: list[Row] = []
    with open(path, "r", encoding="utf-8") as handle:
        for lineno, line in enumerate(handle, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{lineno}: invalid JSON: {exc}") from exc
            if not isinstance(obj, dict):
                raise ValueError(f"{path}:{lineno}: expected a JSON object")
            group = obj.get("group")
            label = obj.get("label")
            if not isinstance(group, str) or not isinstance(label, str):
                raise ValueError(f"{path}:{lineno}: 'group' and 'label' must be strings")
            features = obj.get("features", [])
            if not isinstance(features, list) or not all(
                isinstance(x, (int, float)) for x in features
            ):
                raise ValueError(f"{path}:{lineno}: 'features' must be a list of numbers")
            row_id = obj.get("row_id", f"line{lineno}")
            if not isinstance(row_id, str):
                raise ValueError(f"{path}:{lineno}: 'row_id' must be a string")
            rows.append(
                Row(
                    row_id=row_id,
                    group=group,
                    features=tuple(float(x) for x in features),
                    label=label,
                )
            )
    if not rows:
        raise ValueError(f"{path}: no rows found")
    ids = [r.row_id for r in rows]
    if len(set(ids)) != len(ids):
        raise ValueError(f"{path}: duplicate row_id values")
    return rows


def demo_rows() -> list[Row]:
    """Tiny synthetic ARITHMETIC demonstration dataset (smoke test only).

    100 rows: features (a, b) with a, b in 0..9; label "pos" when a + b >= 9
    else "neg"; group = "g{a}" so each of the 10 groups holds one value of a.
    This dataset exists only to exercise the harness; it says nothing about
    real AI systems.
    """
    rows = []
    for a in range(10):
        for b in range(10):
            rows.append(
                Row(
                    row_id=f"r{a}_{b}",
                    group=f"g{a}",
                    features=(float(a), float(b)),
                    label="pos" if a + b >= 9 else "neg",
                )
            )
    return rows


def canonical_rows_hash(rows: Sequence[Row]) -> str:
    """SHA-256 over a canonical JSON serialization of the rows."""
    payload = [
        [r.row_id, r.group, list(r.features), r.label]
        for r in sorted(rows, key=lambda r: r.row_id)
    ]
    blob = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ---------------------------------------------------------------------------
# Group-disjoint deterministic splits
# ---------------------------------------------------------------------------

def assign_splits(
    rows: Sequence[Row],
    seed: int,
    ratios: tuple[float, float, float] = (0.6, 0.2, 0.2),
) -> dict[str, str]:
    """Assign each GROUP wholly to train/validation/test, deterministically.

    Groups are sorted, shuffled with `random.Random(seed)`, and allocated in
    contiguous blocks targeting `ratios`. Every split receives at least one
    group when at least three groups exist.
    """
    groups = sorted({r.group for r in rows})
    if len(groups) < 3:
        raise ValueError("need at least 3 distinct groups for a 3-way split")
    rng = random.Random(seed)
    rng.shuffle(groups)
    n_groups = len(groups)
    n_train = min(max(int(round(ratios[0] * n_groups)), 1), n_groups - 2)
    n_val = min(max(int(round(ratios[1] * n_groups)), 1), n_groups - 1 - n_train)
    assignment: dict[str, str] = {}
    for g in groups[:n_train]:
        assignment[g] = "train"
    for g in groups[n_train : n_train + n_val]:
        assignment[g] = "validation"
    for g in groups[n_train + n_val :]:
        assignment[g] = "test"
    return assignment


def split_hash(assignment: dict[str, str]) -> str:
    """SHA-256 over the sorted (group, split) assignment."""
    blob = json.dumps(sorted(assignment.items()), separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def rows_by_split(rows: Sequence[Row], assignment: dict[str, str]) -> dict[str, list[Row]]:
    out: dict[str, list[Row]] = {s: [] for s in SPLITS}
    for r in rows:
        out[assignment[r.group]].append(r)
    for s in SPLITS:
        out[s].sort(key=lambda r: r.row_id)
    return out


# ---------------------------------------------------------------------------
# Frozen utility weights
# ---------------------------------------------------------------------------

def checked_weight(label: str, value: float) -> float:
    """Return one finite, nonnegative weight or raise ValueError."""
    try:
        weight = float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"utility weight for {label!r} is not numeric") from exc
    if not math.isfinite(weight) or weight < 0:
        raise ValueError(f"utility weight for {label!r} must be finite and nonnegative")
    return weight


def validate_utility_weights(weights: dict[str, float]) -> dict[str, float]:
    """Validate an explicit weight mapping without changing its labels."""
    return {str(label): checked_weight(str(label), value)
            for label, value in weights.items()}


def utility_denominator(rows: Sequence[Row], weights: dict[str, float]) -> float:
    """Positive finite normalization shared by utility and bootstrapping."""
    denominator = sum(weight_of(weights, r.label) for r in rows)
    if not math.isfinite(denominator) or denominator <= 0:
        raise ValueError("utility weights must have a positive finite denominator")
    return denominator


def freeze_utility_weights(
    train_rows: Sequence[Row],
    scheme: str = "uniform",
    explicit: dict[str, float] | None = None,
) -> dict[str, float]:
    """Freeze per-label utility weights using the TRAIN split only.

    Schemes:
      * "uniform": every label seen in train gets weight 1.0.
      * "inverse_frequency": weight_c proportional to 1/count_c, normalized so
        the mean weight over train rows is exactly 1.0.
      * explicit dict: finite, nonnegative values (labels missing from it
        default to 1.0 at scoring time). Every scored split must have a
        positive finite weight denominator.

    Labels that appear only in validation/test are NOT used to compute weights;
    at scoring time they receive the neutral default weight 1.0.
    """
    if explicit is not None:
        return validate_utility_weights(explicit)
    counts: dict[str, int] = {}
    for r in train_rows:
        counts[r.label] = counts.get(r.label, 0) + 1
    if scheme == "uniform":
        return {label: 1.0 for label in sorted(counts)}
    if scheme == "inverse_frequency":
        raw = {label: 1.0 / c for label, c in counts.items()}
        total = sum(raw[r.label] for r in train_rows)
        scale = len(train_rows) / total if total > 0 else 1.0
        return {label: raw[label] * scale for label in sorted(raw)}
    raise ValueError(f"unknown utility weight scheme: {scheme}")


def weight_of(weights: dict[str, float], label: str) -> float:
    """Validated weight; labels unseen in train get the neutral default 1.0."""
    return checked_weight(label, weights.get(label, 1.0))


def weighted_utility(
    rows: Sequence[Row], correct: Sequence[bool], weights: dict[str, float]
) -> float:
    """Normalized weighted accuracy in [0, 1]: sum(w*correct)/sum(w)."""
    den = utility_denominator(rows, weights)
    num = sum(weight_of(weights, r.label) * (1.0 if c else 0.0)
              for r, c in zip(rows, correct))
    return num / den


def per_row_utility_contributions(
    rows: Sequence[Row], correct: Sequence[bool], weights: dict[str, float]
) -> list[float]:
    """Per-row contributions whose MEAN equals `weighted_utility`.

    Each contribution is n * w(label) * correct / sum(w), so averaging the
    contributions over rows recovers the normalized weighted utility exactly;
    paired bootstrap differences of these contributions therefore estimate
    utility differences on the original [0, 1] scale.
    """
    n = len(rows)
    den = utility_denominator(rows, weights)
    return [
        n * weight_of(weights, r.label) * (1.0 if c else 0.0) / den
        for r, c in zip(rows, correct)
    ]


# ---------------------------------------------------------------------------
# Predictors with exact logical op-counting rules
# ---------------------------------------------------------------------------

class Predictor:
    """Base class. Subclasses document their exact op-counting rules."""

    name: str = "predictor"

    def fit(self, rows: Sequence[Row]) -> OpCounts:
        raise NotImplementedError

    def predict(self, row: Row) -> str:
        raise NotImplementedError

    def predict_ops(self, row: Row) -> OpCounts:
        raise NotImplementedError


class ConstantPredictor(Predictor):
    """Always predicts one fixed label.

    Ops: fit = 1 write (store the constant). predict = 1 read (load it).
    """

    def __init__(self, label: str, name: str | None = None):
        self.label = label
        self.name = name or f"constant:{label}"

    def fit(self, rows: Sequence[Row]) -> OpCounts:
        return OpCounts(flops=0, memory_reads=0, memory_writes=1)

    def predict(self, row: Row) -> str:
        return self.label

    def predict_ops(self, row: Row) -> OpCounts:
        return OpCounts(flops=0, memory_reads=1, memory_writes=0)


class MajorityPredictor(Predictor):
    """Predicts the most frequent train label (ties: lexicographically smallest).

    Ops for fit over n rows with C distinct train labels:
      per row: 1 read (row label) + 1 flop (count update) + 1 write (increment);
      finalize argmax over C counts: C reads + (C-1) flops + 1 write (store).
    Ops for predict: 1 read (load stored majority).
    """

    name = "majority"

    def __init__(self) -> None:
        self.majority_: str | None = None

    def fit(self, rows: Sequence[Row]) -> OpCounts:
        counts: dict[str, int] = {}
        for r in rows:
            counts[r.label] = counts.get(r.label, 0) + 1
        if not counts:
            raise ValueError("majority fit on empty train split")
        self.majority_ = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
        n = len(rows)
        c = len(counts)
        return OpCounts(
            flops=n + (c - 1),
            memory_reads=n + c,
            memory_writes=n + 1,
        )

    def predict(self, row: Row) -> str:
        assert self.majority_ is not None, "fit must be called first"
        return self.majority_

    def predict_ops(self, row: Row) -> OpCounts:
        return OpCounts(flops=0, memory_reads=1, memory_writes=0)


class RandomPredictor(Predictor):
    """Fixed-seed uniform random predictor over the sorted train label set.

    The draw for a row depends only on (seed, row_id), so predictions are
    order-independent and exactly reproducible.

    Ops: fit = len(labels)+1 writes (store label table and seed state).
    predict = 2 reads (RNG state, label table) + 1 flop (draw + index)
    + 1 write (advance RNG state).
    """

    def __init__(self, seed: int, labels: Sequence[str], name: str | None = None):
        self.seed = seed
        self.labels = sorted(labels)
        if not self.labels:
            raise ValueError("random predictor needs at least one label")
        self.name = name or f"random:seed{seed}"

    def fit(self, rows: Sequence[Row]) -> OpCounts:
        return OpCounts(flops=0, memory_reads=0, memory_writes=len(self.labels) + 1)

    def predict(self, row: Row) -> str:
        rng = random.Random(f"{self.seed}:{row.row_id}")
        return self.labels[rng.randrange(len(self.labels))]

    def predict_ops(self, row: Row) -> OpCounts:
        return OpCounts(flops=1, memory_reads=2, memory_writes=1)


class NearestCentroidPredictor(Predictor):
    """Nearest-centroid classifier over numeric feature vectors (squared Euclidean).

    Ops for fit over n rows, feature dimension d, C distinct train labels:
      per row: (2d+1) reads (d features + d accumulators + 1 count)
               + (d+1) flops (d adds + 1 count increment)
               + (d+1) writes (d accumulators + 1 count);
      finalize per class: (d+1) reads (d accumulators + 1 count)
               + d flops (divisions) + d writes (store centroid).
    Ops for predict:
      per class: 2d reads (centroid + features)
               + (2d + max(d-1, 0)) flops (d subtracts + d multiplies + adds)
               + 1 write (store distance);
      argmin over C distances: C reads + (C-1) flops + 1 write (store label).
    Ties break toward the lexicographically smallest label.
    """

    name = "nearest_centroid"

    def __init__(self) -> None:
        self.centroids_: dict[str, tuple[float, ...]] = {}
        self.dim_: int = 0

    def fit(self, rows: Sequence[Row]) -> OpCounts:
        if not rows:
            raise ValueError("centroid fit on empty train split")
        self.dim_ = len(rows[0].features)
        for r in rows:
            if len(r.features) != self.dim_:
                raise ValueError("inconsistent feature dimensions")
        sums: dict[str, list[float]] = {}
        counts: dict[str, int] = {}
        for r in rows:
            acc = sums.setdefault(r.label, [0.0] * self.dim_)
            for j in range(self.dim_):
                acc[j] += r.features[j]
            counts[r.label] = counts.get(r.label, 0) + 1
        self.centroids_ = {
            label: tuple(sums[label][j] / counts[label] for j in range(self.dim_))
            for label in sorted(sums)
        }
        n = len(rows)
        c = len(counts)
        d = self.dim_
        return OpCounts(
            flops=n * (d + 1) + c * d,
            memory_reads=n * (2 * d + 1) + c * (d + 1),
            memory_writes=n * (d + 1) + c * d,
        )

    def _dist2(self, features: tuple[float, ...], centroid: tuple[float, ...]) -> float:
        return sum((features[j] - centroid[j]) ** 2 for j in range(self.dim_))

    def predict(self, row: Row) -> str:
        if not self.centroids_:
            raise ValueError("fit must be called first")
        best_label: str | None = None
        best_dist = math.inf
        for label in sorted(self.centroids_):
            dist = self._dist2(row.features, self.centroids_[label])
            if dist < best_dist:
                best_dist = dist
                best_label = label
        assert best_label is not None
        return best_label

    def predict_ops(self, row: Row) -> OpCounts:
        c = len(self.centroids_)
        d = self.dim_
        per_class_flops = 2 * d + max(d - 1, 0)
        return OpCounts(
            flops=c * per_class_flops + (c - 1),
            memory_reads=c * (2 * d) + c,
            memory_writes=c + 1,
        )


def build_predictors(
    names: Sequence[str], train_rows: Sequence[Row], seed: int
) -> list[Predictor]:
    """Build the requested predictors from the TRAIN split only."""
    train_labels = sorted({r.label for r in train_rows})
    predictors: list[Predictor] = []
    for name in names:
        if name == "constant":
            # Constant at the lexicographically smallest train label; distinct
            # from the majority baseline whenever the majority label differs.
            predictors.append(ConstantPredictor(train_labels[0]))
        elif name == "majority":
            predictors.append(MajorityPredictor())
        elif name == "random":
            predictors.append(RandomPredictor(seed, train_labels))
        elif name == "centroid":
            predictors.append(NearestCentroidPredictor())
        else:
            raise ValueError(f"unknown predictor: {name}")
    return predictors


# ---------------------------------------------------------------------------
# Statistical intervals
# ---------------------------------------------------------------------------

def wilson_interval(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    """Wilson score interval for a binomial proportion k/n."""
    if n <= 0:
        return (0.0, 0.0)
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2 * n)) / denom
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def paired_bootstrap_ci(
    diffs: Sequence[float],
    seed: int,
    iterations: int = 2000,
    alpha: float = 0.05,
) -> tuple[float, float, float]:
    """Paired bootstrap percentile CI for the mean of per-row differences.

    Resamples row indices with replacement using `random.Random(seed)`, so the
    interval is exactly reproducible for a fixed seed and input.
    Returns (observed_mean, ci_low, ci_high).
    """
    n = len(diffs)
    if n == 0:
        return (0.0, 0.0, 0.0)
    observed = sum(diffs) / n
    rng = random.Random(seed)
    means: list[float] = []
    for _ in range(iterations):
        total = 0.0
        for _ in range(n):
            total += diffs[rng.randrange(n)]
        means.append(total / n)
    means.sort()
    lo_idx = int(math.floor((alpha / 2.0) * iterations))
    hi_idx = int(math.ceil((1.0 - alpha / 2.0) * iterations)) - 1
    lo_idx = min(max(lo_idx, 0), iterations - 1)
    hi_idx = min(max(hi_idx, 0), iterations - 1)
    return (observed, means[lo_idx], means[hi_idx])


# ---------------------------------------------------------------------------
# Pareto frontier
# ---------------------------------------------------------------------------

def pareto_dominates(p: dict, q: dict) -> bool:
    """True when p is at least as good as q on every axis and strictly better
    on at least one. Axes: utility (higher better), flops/reads/writes (lower)."""
    no_worse = (
        p["utility"] >= q["utility"]
        and p["flops"] <= q["flops"]
        and p["memory_reads"] <= q["memory_reads"]
        and p["memory_writes"] <= q["memory_writes"]
    )
    strictly_better = (
        p["utility"] > q["utility"]
        or p["flops"] < q["flops"]
        or p["memory_reads"] < q["memory_reads"]
        or p["memory_writes"] < q["memory_writes"]
    )
    return no_worse and strictly_better


def pareto_frontier(points: Sequence[dict]) -> list[dict]:
    """Non-dominated points under `pareto_dominates`."""
    frontier = []
    for p in points:
        if not any(pareto_dominates(q, p) for q in points if q is not p):
            frontier.append(p)
    return sorted(frontier, key=lambda p: (-p["utility"], p["flops"], p["name"]))


# ---------------------------------------------------------------------------
# Evaluation
# ---------------------------------------------------------------------------

@dataclass
class SplitMetrics:
    split: str
    n_rows: int
    utility: float
    accuracy: float
    wilson_lo: float
    wilson_hi: float
    inference_ops: OpCounts
    contributions: list[float]


@dataclass
class PredictorResult:
    name: str
    train_ops: OpCounts
    metrics: dict[str, SplitMetrics]

    def aggregate_ops(self, split: str) -> OpCounts:
        return self.train_ops + self.metrics[split].inference_ops


def evaluate_predictor(
    predictor: Predictor,
    split_rows: dict[str, list[Row]],
    weights: dict[str, float],
) -> PredictorResult:
    train_ops = predictor.fit(split_rows["train"])
    metrics: dict[str, SplitMetrics] = {}
    for split in ("validation", "test"):
        rows = split_rows[split]
        correct = []
        ops = OpCounts()
        for r in rows:
            pred = predictor.predict(r)
            correct.append(pred == r.label)
            ops = ops + predictor.predict_ops(r)
        k = sum(1 for c in correct if c)
        lo, hi = wilson_interval(k, len(rows))
        metrics[split] = SplitMetrics(
            split=split,
            n_rows=len(rows),
            utility=weighted_utility(rows, correct, weights),
            accuracy=(k / len(rows)) if rows else 0.0,
            wilson_lo=lo,
            wilson_hi=hi,
            inference_ops=ops,
            contributions=per_row_utility_contributions(rows, correct, weights),
        )
    return PredictorResult(predictor.name, train_ops, metrics)


def pareto_points(results: Sequence[PredictorResult], split: str = "test") -> list[dict]:
    points = []
    for res in results:
        agg = res.aggregate_ops(split)
        points.append(
            {
                "name": res.name,
                "utility": res.metrics[split].utility,
                "flops": agg.flops,
                "memory_reads": agg.memory_reads,
                "memory_writes": agg.memory_writes,
            }
        )
    return points


# ---------------------------------------------------------------------------
# Self-checks: op counters on tiny hand-computed cases
# ---------------------------------------------------------------------------

def run_self_checks(seed: int = 12345) -> list[tuple[str, bool, str]]:
    """Validate counters and statistics on tiny hand-computed cases.

    Each case is computed by hand in the docstring of the check; the harness
    must reproduce the hand values exactly.
    """
    checks: list[tuple[str, bool, str]] = []

    def record(name: str, ok: bool, detail: str) -> None:
        checks.append((name, ok, detail))

    # 1. Constant predictor: fit (0,0,1); predict (0,1,0).
    const = ConstantPredictor("neg")
    fit_ops = const.fit([Row("a", "g", (0.0,), "neg")])
    pred_ops = const.predict_ops(Row("a", "g", (0.0,), "neg"))
    record(
        "constant ops",
        fit_ops.as_tuple() == (0, 0, 1) and pred_ops.as_tuple() == (0, 1, 0),
        f"fit={fit_ops.as_tuple()} (hand: (0,0,1)), predict={pred_ops.as_tuple()} (hand: (0,1,0))",
    )

    # 2. Majority on labels [neg, pos, pos]: n=3, C=2.
    #    hand: flops = 3 + (2-1) = 4, reads = 3 + 2 = 5, writes = 3 + 1 = 4; label "pos".
    maj = MajorityPredictor()
    train3 = [
        Row("r1", "g1", (0.0,), "neg"),
        Row("r2", "g2", (0.0,), "pos"),
        Row("r3", "g3", (0.0,), "pos"),
    ]
    fit_ops = maj.fit(train3)
    record(
        "majority ops",
        fit_ops.as_tuple() == (4, 5, 4) and maj.predict(train3[0]) == "pos",
        f"fit={fit_ops.as_tuple()} (hand: (4,5,4)), label={maj.predict(train3[0])!r} (hand: 'pos')",
    )

    # 3. Random predictor: fit writes = C+1; predict (1 flop, 2 reads, 1 write);
    #    same (seed, row_id) gives the same label across instances.
    rnd = RandomPredictor(seed, ["neg", "pos"])
    fit_ops = rnd.fit(train3)
    pred_ops = rnd.predict_ops(train3[0])
    rnd2 = RandomPredictor(seed, ["neg", "pos"])
    same = all(rnd.predict(r) == rnd2.predict(r) for r in train3)
    record(
        "random ops + determinism",
        fit_ops.as_tuple() == (0, 0, 3)
        and pred_ops.as_tuple() == (1, 2, 1)
        and same,
        f"fit={fit_ops.as_tuple()} (hand: (0,0,3)), predict={pred_ops.as_tuple()} (hand: (1,2,1)), reproducible={same}",
    )

    # 4. Nearest centroid, hand case: d=2, C=2, n=3.
    #    train: x:(0,0), x:(2,0), y:(0,2)  -> centroids x=(1,0), y=(0,2).
    #    hand fit: flops = 3*(2+1) + 2*2 = 13, reads = 3*(2*2+1) + 2*(2+1) = 21,
    #              writes = 3*(2+1) + 2*2 = 13.
    #    hand predict (1,1): flops = 2*(2*2+1) + 1 = 11, reads = 2*(2*2) + 2 = 10,
    #              writes = 2 + 1 = 3; distances 1 vs 2 -> "x".
    cent = NearestCentroidPredictor()
    ctrain = [
        Row("c1", "g1", (0.0, 0.0), "x"),
        Row("c2", "g2", (2.0, 0.0), "x"),
        Row("c3", "g3", (0.0, 2.0), "y"),
    ]
    fit_ops = cent.fit(ctrain)
    probe = Row("p1", "g9", (1.0, 1.0), "x")
    pred_ops = cent.predict_ops(probe)
    pred = cent.predict(probe)
    record(
        "centroid ops",
        fit_ops.as_tuple() == (13, 21, 13)
        and pred_ops.as_tuple() == (11, 10, 3)
        and pred == "x"
        and cent.centroids_ == {"x": (1.0, 0.0), "y": (0.0, 2.0)},
        f"fit={fit_ops.as_tuple()} (hand: (13,21,13)), predict={pred_ops.as_tuple()} (hand: (11,10,3)), pred={pred!r} (hand: 'x')",
    )

    # 5. Wilson interval hand case: k=5, n=10, z=1.96.
    #    hand: center = 0.5 exactly, half-width = 1.96*sqrt(0.025 + 0.009604)/1.38416
    #          = 0.26340959... -> (0.23658959, 0.76341041).
    lo, hi = wilson_interval(5, 10)
    record(
        "wilson interval",
        abs(lo - 0.23658959) < 1e-6 and abs(hi - 0.76341041) < 1e-6,
        f"got ({lo:.6f}, {hi:.6f}) (hand: (0.236590, 0.763410))",
    )

    # 6. Splits: group-disjoint and deterministic on the demo dataset.
    rows = demo_rows()
    a1 = assign_splits(rows, seed)
    a2 = assign_splits(rows, seed)
    by_split = rows_by_split(rows, a1)
    disjoint = all(
        not ({r.group for r in by_split[s1]} & {r.group for r in by_split[s2]})
        for i, s1 in enumerate(SPLITS)
        for s2 in SPLITS[i + 1 :]
    )
    sizes = {s: len(by_split[s]) for s in SPLITS}
    record(
        "group-disjoint deterministic splits",
        a1 == a2 and disjoint and all(by_split[s] for s in SPLITS),
        f"sizes={sizes} deterministic={a1 == a2} disjoint={disjoint}",
    )

    # 7. Pareto frontier hand case: A(0.9, 10, 5, 5) dominates B(0.8, 10, 5, 5);
    #    C(0.95, 100, 5, 5) and A are mutually non-dominated.
    pts = [
        {"name": "A", "utility": 0.9, "flops": 10, "memory_reads": 5, "memory_writes": 5},
        {"name": "B", "utility": 0.8, "flops": 10, "memory_reads": 5, "memory_writes": 5},
        {"name": "C", "utility": 0.95, "flops": 100, "memory_reads": 5, "memory_writes": 5},
    ]
    front = [p["name"] for p in pareto_frontier(pts)]
    record(
        "pareto frontier",
        front == ["C", "A"],
        f"frontier={front} (hand: ['C', 'A'])",
    )

    # 8. Paired bootstrap determinism: same seed, same interval.
    diffs = [0.1, -0.2, 0.3, 0.0, 0.2, -0.1, 0.05, 0.15]
    ci1 = paired_bootstrap_ci(diffs, seed, iterations=500)
    ci2 = paired_bootstrap_ci(diffs, seed, iterations=500)
    record(
        "bootstrap determinism",
        ci1 == ci2 and abs(ci1[0] - sum(diffs) / len(diffs)) < 1e-12,
        f"ci={tuple(round(x, 6) for x in ci1)} reproducible={ci1 == ci2}",
    )

    return checks


# ---------------------------------------------------------------------------
# Report rendering
# ---------------------------------------------------------------------------

def self_checks_ok(checks: Sequence[tuple[str, bool, str]]) -> bool:
    """Fail closed on any failed or missing self-check."""
    return bool(checks) and all(ok for _, ok, _ in checks)


def render_report(
    *,
    dataset_desc: str,
    dataset_hash: str,
    assignment: dict[str, str],
    split_rows: dict[str, list[Row]],
    weights: dict[str, float],
    weight_scheme: str,
    results: Sequence[PredictorResult],
    seed: int,
    bootstrap_iterations: int,
    self_checks: Sequence[tuple[str, bool, str]],
    reference_name: str,
) -> str:
    lines: list[str] = []
    add = lines.append
    add("HELD-OUT TASK-WEIGHTED UTILITY / LOGICAL-COST BENCHMARK")
    add(f"Evidence label: {EVIDENCE_LABEL}")
    add("")
    add(f"Dataset: {dataset_desc}")
    add(f"Dataset SHA256: {dataset_hash}")
    add(f"Split SHA256: {split_hash(assignment)}")
    add(f"Split seed: {seed}; bootstrap iterations: {bootstrap_iterations} (fixed seed {seed + 1})")
    sizes = ", ".join(
        f"{s}={len(split_rows[s])} rows/{len({r.group for r in split_rows[s]})} groups"
        for s in SPLITS
    )
    add(f"Split sizes: {sizes}")
    add(f"Utility weight scheme: {weight_scheme} (frozen from TRAIN only)")
    train_counts: dict[str, int] = {}
    for r in split_rows["train"]:
        train_counts[r.label] = train_counts.get(r.label, 0) + 1
    add("Train label counts (the only data used to freeze weights): "
        + json.dumps(train_counts, sort_keys=True))
    add("Frozen utility weights: " + json.dumps(weights, sort_keys=True))
    add("Labels unseen in train score with the neutral default weight 1.0.")
    add("")
    add("SELF-CHECKS (logical op counters vs hand-computed values)")
    all_ok = self_checks_ok(self_checks)
    for name, ok, detail in self_checks:
        add(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    add(f"  self-check summary: {'PASS' if all_ok else 'FAIL'}")
    add("")
    header = (
        "predictor,split,n,utility,accuracy,wilson_lo,wilson_hi,"
        "train_cost,infer_flops,infer_reads,infer_writes,agg_flops,agg_reads,agg_writes,"
        "agg_cost,utility_per_agg_cost"
    )
    add("PER-PREDICTOR RESULTS (logical counts, not hardware measurements)")
    add(header)
    for res in results:
        for split in ("validation", "test"):
            m = res.metrics[split]
            agg = res.aggregate_ops(split)
            eff = m.utility / agg.total() if agg.total() > 0 else float("nan")
            add(
                f"{res.name},{split},{m.n_rows},{m.utility:.6f},{m.accuracy:.6f},"
                f"{m.wilson_lo:.6f},{m.wilson_hi:.6f},{res.train_ops.total()},"
                f"{m.inference_ops.flops},{m.inference_ops.memory_reads},{m.inference_ops.memory_writes},"
                f"{agg.flops},{agg.memory_reads},{agg.memory_writes},{agg.total()},{eff:.6f}"
            )
    add("")
    add(
        "PAIRED BOOTSTRAP UTILITY DIFFERENCES vs reference "
        f"'{reference_name}' (test split, per-row weighted utility contributions)"
    )
    add("predictor,mean_diff,ci_lo,ci_hi")
    ref = next((r for r in results if r.name == reference_name), None)
    if ref is not None:
        for res in results:
            if res.name == reference_name:
                continue
            diffs = [
                a - b
                for a, b in zip(
                    res.metrics["test"].contributions, ref.metrics["test"].contributions
                )
            ]
            mean, lo, hi = paired_bootstrap_ci(diffs, seed + 1, bootstrap_iterations)
            add(f"{res.name},{mean:.6f},{lo:.6f},{hi:.6f}")
    else:
        add("(reference predictor not present; bootstrap comparison skipped)")
    add("")
    add("PARETO FRONTIER (test split; axes: utility up, aggregate flops/reads/writes down)")
    points = pareto_points(results, "test")
    frontier = pareto_frontier(points)
    dominated = [p["name"] for p in points if p not in frontier]
    add("frontier: " + (", ".join(p["name"] for p in frontier) if frontier else "(none)"))
    add("dominated: " + (", ".join(dominated) if dominated else "(none)"))
    for p in frontier:
        add(
            f"  {p['name']}: utility={p['utility']:.6f} flops={p['flops']} "
            f"reads={p['memory_reads']} writes={p['memory_writes']}"
        )
    add("")
    add("LIMITATIONS")
    add("  - Logical FLOP/read/write counts follow fixed counting rules; they are not")
    add("    measured hardware costs and say nothing about real energy or latency.")
    add("  - The built-in arithmetic dataset is a smoke test of the plumbing only.")
    add("  - Real evaluation needs an external JSONL dataset (--dataset) and real")
    add("    hardware measurement, both external to this repository.")
    add("  - Bootstrap and Wilson intervals quantify split-level sampling noise only.")
    add("  - External reports can contain dataset-derived label names; review before publication.")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Top-level driver
# ---------------------------------------------------------------------------

def run_benchmark(
    rows: Sequence[Row],
    *,
    dataset_desc: str,
    dataset_hash: str,
    seed: int = 20260101,
    bootstrap_iterations: int = 2000,
    weight_scheme: str = "uniform",
    explicit_weights: dict[str, float] | None = None,
    predictor_names: Sequence[str] = ("constant", "majority", "random", "centroid"),
    self_checks: Sequence[tuple[str, bool, str]] | None = None,
) -> str:
    assignment = assign_splits(rows, seed)
    split_rows = rows_by_split(rows, assignment)
    weights = freeze_utility_weights(split_rows["train"], weight_scheme, explicit_weights)
    predictors = build_predictors(predictor_names, split_rows["train"], seed)
    results = [evaluate_predictor(p, split_rows, weights) for p in predictors]
    reference = "majority" if any(r.name == "majority" for r in results) else results[0].name
    checks = run_self_checks(seed) if self_checks is None else self_checks
    return render_report(
        dataset_desc=dataset_desc,
        dataset_hash=dataset_hash,
        assignment=assignment,
        split_rows=split_rows,
        weights=weights,
        weight_scheme=weight_scheme if explicit_weights is None else "explicit",
        results=results,
        seed=seed,
        bootstrap_iterations=bootstrap_iterations,
        self_checks=checks,
        reference_name=reference,
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--dataset", type=Path, default=None, help="external JSONL dataset path")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="output report path")
    parser.add_argument("--seed", type=int, default=20260101)
    parser.add_argument("--bootstrap", type=int, default=2000, help="bootstrap iterations")
    parser.add_argument(
        "--utility-weights",
        choices=["uniform", "inverse_frequency"],
        default="uniform",
    )
    parser.add_argument(
        "--weights-json",
        type=str,
        default=None,
        help='explicit frozen weights, e.g. \'{"pos": 2.0, "neg": 1.0}\'',
    )
    parser.add_argument(
        "--predictors",
        type=str,
        default="constant,majority,random,centroid",
        help="comma-separated subset of: constant,majority,random,centroid",
    )
    args = parser.parse_args(argv)

    if args.dataset is not None:
        rows = load_jsonl(args.dataset)
        dataset_desc = EXTERNAL_DATASET_DESC
        dataset_hash = file_hash(args.dataset)
    else:
        rows = demo_rows()
        dataset_desc = "built-in arithmetic DEMO dataset (SMOKE TEST ONLY, not real-AI evidence)"
        dataset_hash = canonical_rows_hash(rows)

    explicit = json.loads(args.weights_json) if args.weights_json else None
    predictor_names = [p.strip() for p in args.predictors.split(",") if p.strip()]

    checks = run_self_checks(args.seed)
    report = run_benchmark(
        rows,
        dataset_desc=dataset_desc,
        dataset_hash=dataset_hash,
        seed=args.seed,
        bootstrap_iterations=args.bootstrap,
        weight_scheme=args.utility_weights,
        explicit_weights=explicit,
        predictor_names=predictor_names,
        self_checks=checks,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(report, encoding="utf-8")
    print(report, end="")
    print(f"\nReport written to {args.out.name}")
    return 0 if self_checks_ok(checks) else 1


if __name__ == "__main__":
    raise SystemExit(main())
