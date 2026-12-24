"""Minimal two-worker task-assignment simulator with finite entropy diagnostics.

The model uses a joint PMF over (task type T, local observation L, global G).
All policy estimates and selection decisions use only this offline PMF, the service
matrix, and configured costs. Online policies receive only their permitted inputs;
controller selection never reads evaluation observations or simulation results.

Run: scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
Tests: scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py

All times are milliseconds. Core batch operations use NumPy array operations.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
ZERO_TOL = 1e-12


@dataclass(frozen=True)
class PolicyCost:
    """Costs on one per-batch timeline; observation+communication are per task."""

    assignment_ms: float
    observation_ms_per_task: float
    communication_ms_per_task: float
    synchronization_ms: float

    @property
    def per_task_ms(self) -> float:
        return self.observation_ms_per_task + self.communication_ms_per_task


@dataclass(frozen=True)
class Scenario:
    """A small joint task/observation model and its policy costs."""

    name: str
    joint_pmf: np.ndarray  # axes: task type T, local L, global G
    service_ms: np.ndarray  # axes: worker, task type
    costs: dict[str, PolicyCost]
    tasks_per_batch: int = 20_000
    batches: int = 32
    seed: int = 20_261_224


@dataclass(frozen=True)
class Information:
    h_target: float
    h_local: float
    mi_local: float
    mi_pair: float
    delta: float


@dataclass(frozen=True)
class Candidate:
    name: str
    kind: str
    cost: PolicyCost
    estimated_makespan_ms: float
    decoder: np.ndarray | None = None
    observation_rows: np.ndarray | None = None
    fraction_worker_zero: float | None = None
    worker_zero_count: int | None = None
    worker_zero_count_alt: int | None = None
    alternate_weight: float = 0.0


@dataclass(frozen=True)
class Selection:
    adaptive: str
    gated: str
    global_benefit_ms: float
    global_admitted: bool


def entropy(probabilities: np.ndarray) -> float:
    """Shannon entropy in nats, with the convention 0 log 0 = 0."""
    p = np.asarray(probabilities, dtype=np.float64).ravel()
    logp = np.zeros_like(p)
    np.log(p, out=logp, where=p > 0)
    return float(-np.sum(np.where(p > 0, p * logp, 0.0)))


def information(scenario: Scenario) -> Information:
    """Exact finite observation-channel diagnostics from the full joint PMF."""
    joint = scenario.joint_pmf
    h_target = entropy(joint.sum(axis=(1, 2)))
    h_local = entropy(joint.sum(axis=(0, 2)))
    h_pair = entropy(joint.sum(axis=0))
    h_target_local = entropy(joint.sum(axis=2))
    h_all = entropy(joint)
    mi_local = h_target + h_local - h_target_local
    mi_pair = h_target + h_pair - h_all
    return Information(h_target, h_local, mi_local, mi_pair, mi_pair - mi_local)


def support(scenario: Scenario) -> dict[str, np.ndarray | int]:
    """Flatten nonzero joint-PMF cells into rows used by vectorized simulation."""
    type_rows, local_rows, global_rows = np.nonzero(scenario.joint_pmf)
    probability = scenario.joint_pmf[type_rows, local_rows, global_rows]
    raw_pair_rows = local_rows * scenario.joint_pmf.shape[2] + global_rows
    local_values, compact_local = np.unique(local_rows, return_inverse=True)
    pair_values, compact_pair = np.unique(raw_pair_rows, return_inverse=True)
    return {
        "probability": probability,
        "type": type_rows,
        "local": compact_local.ravel(),
        "pair": compact_pair.ravel(),
        "n_local": len(local_values),
        "n_pair": len(pair_values),
    }


def row_occupancy_ms(
    scenario: Scenario, rows: dict[str, np.ndarray | int], cost: PolicyCost
) -> np.ndarray:
    """Service plus observation/communication occupancy for each support row/worker."""
    return scenario.service_ms[:, rows["type"]].T + cost.per_task_ms


def fraction_candidate(scenario: Scenario, name: str, optimize: bool) -> Candidate:
    """Score realizable integer counts for round-robin or static assignment."""
    cost = scenario.costs[name]
    rows = support(scenario)
    probability = rows["probability"]
    occupancy = row_occupancy_ms(scenario, rows, cost)
    task_count = scenario.tasks_per_batch

    def estimates_for_counts(counts: np.ndarray) -> np.ndarray:
        fractions = counts / task_count
        load_zero = fractions * (probability @ occupancy[:, 0])
        load_one = (1.0 - fractions) * (probability @ occupancy[:, 1])
        return (
            cost.assignment_ms
            + task_count * np.maximum(load_zero, load_one)
            + cost.synchronization_ms
        )

    if optimize:
        counts = np.arange(task_count + 1)
        estimates = estimates_for_counts(counts)
        best = int(np.argmin(estimates))
        return Candidate(
            name,
            name,
            cost,
            float(estimates[best]),
            fraction_worker_zero=float(counts[best] / task_count),
            worker_zero_count=int(counts[best]),
        )

    # Alternate the starting worker. Score both parities with their actual frequencies.
    counts = np.array([(task_count + 1) // 2, task_count // 2])
    estimates = estimates_for_counts(counts)
    weights = np.array([
        (scenario.batches + 1) // 2,
        scenario.batches // 2,
    ]) / scenario.batches
    return Candidate(
        name,
        name,
        cost,
        float(weights @ estimates),
        fraction_worker_zero=float(counts[0] / task_count),
        worker_zero_count=int(counts[0]),
        worker_zero_count_alt=int(counts[1]),
        alternate_weight=float(weights[1]),
    )


def decoder_candidate(scenario: Scenario, name: str) -> Candidate:
    """Enumerate small observation decoders against estimated batch makespan."""
    cost = scenario.costs[name]
    rows = support(scenario)
    observation = rows["local" if name == "local" else "pair"]
    observation_count = int(rows["n_local" if name == "local" else "n_pair"])
    if observation_count > 8:
        raise ValueError("decoder enumeration is limited to eight observation values")
    probability = rows["probability"]
    occupancy = row_occupancy_ms(scenario, rows, cost)

    codes = np.arange(1 << observation_count)
    bits = (codes[:, None] >> np.arange(observation_count)) & 1
    assigned = bits[:, observation]
    one_hot = np.eye(2)[assigned]
    loads = np.einsum("r,crw,rw->cw", probability, one_hot, occupancy)
    estimates = (
        cost.assignment_ms
        + scenario.tasks_per_batch * loads.max(axis=1)
        + cost.synchronization_ms
    )
    # Ties: lower total occupancy, then increasing integer code (observation 0 is LSB).
    order = np.lexsort((codes, loads.sum(axis=1), estimates))
    best = int(order[0])
    return Candidate(
        name,
        name,
        cost,
        float(estimates[best]),
        decoder=bits[best],
        observation_rows=observation,
    )


def build_candidates(scenario: Scenario) -> dict[str, Candidate]:
    return {
        "round-robin": fraction_candidate(scenario, "round-robin", optimize=False),
        "static": fraction_candidate(scenario, "static", optimize=True),
        "local": decoder_candidate(scenario, "local"),
        "global": decoder_candidate(scenario, "global"),
    }


def select_controllers(
    candidates: dict[str, Candidate], info: Information, zero_tol: float = ZERO_TOL
) -> Selection:
    """Offline heuristic selection; only the delta-I gate differs between controllers."""
    non_global = ("round-robin", "static", "local")
    incumbent = min(
        (candidates[name] for name in non_global),
        key=lambda c: c.estimated_makespan_ms,
    )
    global_candidate = candidates["global"]
    benefit = incumbent.estimated_makespan_ms - global_candidate.estimated_makespan_ms
    admitted = info.delta > zero_tol and benefit > 0.0

    adaptive = min(candidates.values(), key=lambda c: c.estimated_makespan_ms).name
    allowed = [candidates[name] for name in non_global]
    if admitted:
        allowed.append(global_candidate)
    gated = min(allowed, key=lambda c: c.estimated_makespan_ms).name
    return Selection(adaptive, gated, float(benefit), admitted)


def sample_rows(scenario: Scenario) -> np.ndarray:
    """Sample common support rows; policies later receive only permitted fields."""
    rows = support(scenario)
    rng = np.random.default_rng(scenario.seed)
    return rng.choice(
        len(rows["probability"]),
        size=(scenario.batches, scenario.tasks_per_batch),
        p=rows["probability"],
    )


def simulate(
    scenario: Scenario,
    candidate: Candidate,
    rows: np.ndarray,
    support_rows: dict[str, np.ndarray | int],
) -> dict[str, np.ndarray]:
    """Simulate FIFO workers with common batch arrivals and explicit overhead."""
    batch_count, task_count = rows.shape
    types = support_rows["type"][rows]
    if candidate.kind in ("local", "global"):
        assignment = candidate.decoder[candidate.observation_rows[rows]]
    elif candidate.kind == "static":
        assignment = np.broadcast_to(
            (np.arange(task_count)[None, :] >= candidate.worker_zero_count).astype(np.int64),
            (batch_count, task_count),
        )
    elif candidate.kind == "round-robin":
        assignment = (
            np.arange(task_count)[None, :] + np.arange(batch_count)[:, None]
        ) % 2
    else:
        raise ValueError(f"unknown policy kind: {candidate.kind}")

    one_hot = np.eye(2)[assignment]
    service = np.moveaxis(scenario.service_ms[:, types], 0, -1)
    occupancy = (service + candidate.cost.per_task_ms) * one_hot
    cumulative = np.cumsum(occupancy, axis=1)
    completion = candidate.cost.assignment_ms + np.sum(cumulative * one_hot, axis=2)
    loads = occupancy.sum(axis=1)
    makespan = (
        candidate.cost.assignment_ms
        + loads.max(axis=1)
        + candidate.cost.synchronization_ms
    )
    result = {
        "makespan_ms": makespan,
        "mean_completion_ms": completion.mean(axis=1),
        "p95_completion_ms": np.percentile(completion, 95, axis=1),
        "throughput_tasks_per_s": 1000.0 * task_count / makespan,
        "max_completion_ms": completion.max(axis=1),
        "worker_zero_tasks": one_hot[..., 0].sum(axis=1),
    }
    np.testing.assert_allclose(
        makespan, result["max_completion_ms"] + candidate.cost.synchronization_ms,
        rtol=0, atol=1e-9,
    )
    np.testing.assert_allclose(
        result["throughput_tasks_per_s"], 1000.0 * task_count / makespan,
        rtol=0, atol=1e-9,
    )
    return result


def ranking_robustness(
    scenario: Scenario, seeds: tuple[int, ...] = (11, 101, 1009, 10007, 100003)
) -> list[dict[str, object]]:
    """Post-hoc estimated-versus-simulated ranking checks on independent smaller runs."""
    checks: list[dict[str, object]] = []
    for seed in seeds:
        robust = replace(scenario, tasks_per_batch=2000, batches=8, seed=seed)
        candidates = build_candidates(robust)
        estimated_order = tuple(
            sorted(candidates, key=lambda name: candidates[name].estimated_makespan_ms)
        )
        rows = sample_rows(robust)
        support_rows = support(robust)
        means = {
            name: float(
                np.mean(simulate(robust, candidate, rows, support_rows)["makespan_ms"])
            )
            for name, candidate in candidates.items()
        }
        simulated_order = tuple(sorted(candidates, key=lambda name: means[name]))
        checks.append({
            "seed": seed,
            "agreement": estimated_order == simulated_order,
            "estimated": estimated_order,
            "simulated": simulated_order,
        })
    return checks


def mean_sd(values: np.ndarray) -> str:
    return f"{np.mean(values):.3f} ± {np.std(values, ddof=1):.3f}"


def run_scenario(scenario: Scenario) -> list[str]:
    """Evaluate policies on common random batches and report paired differences."""
    joint = scenario.joint_pmf
    assert joint.ndim == 3 and scenario.service_ms.shape == (2, joint.shape[0])
    np.testing.assert_allclose(joint.sum(), 1.0, rtol=0, atol=ZERO_TOL)
    assert np.all(joint >= 0.0) and scenario.tasks_per_batch > 0 and scenario.batches > 1

    info = information(scenario)
    assert np.all(np.isfinite(list(info.__dict__.values())))
    assert info.delta >= -ZERO_TOL
    candidates = build_candidates(scenario)
    selection = select_controllers(candidates, info)
    rows = sample_rows(scenario)
    support_rows = support(scenario)
    simulated = {
        name: simulate(scenario, candidate, rows, support_rows)
        for name, candidate in candidates.items()
    }
    evaluated = dict(simulated)
    evaluated["adaptive"] = simulated[selection.adaptive]
    evaluated["entropy-gated"] = simulated[selection.gated]
    robustness = ranking_robustness(scenario)
    estimated_order = tuple(
        sorted(candidates, key=lambda name: candidates[name].estimated_makespan_ms)
    )
    simulated_order = tuple(sorted(
        candidates,
        key=lambda name: float(np.mean(simulated[name]["makespan_ms"])),
    ))
    ranking_lines = [
        f"ranking check seed={check['seed']} agreement={check['agreement']}; "
        f"estimated={check['estimated']}; simulated={check['simulated']}"
        for check in robustness
    ]
    rr_candidate = candidates["round-robin"]
    rr_count_text = str(rr_candidate.worker_zero_count)
    if rr_candidate.worker_zero_count_alt != rr_candidate.worker_zero_count:
        rr_count_text += f"/{rr_candidate.worker_zero_count_alt} by parity"

    lines = [
        f"## {scenario.name}",
        f"H(T)={info.h_target:.9f} nats; H(L)={info.h_local:.9f}; "
        f"I(T;L)={info.mi_local:.9f}; I(T;(L,G))={info.mi_pair:.9f}; "
        f"delta-I={info.delta:.9f}",
        f"estimated global benefit vs best non-global={selection.global_benefit_ms:.3f} ms/batch; "
        f"global admitted={selection.global_admitted}; "
        f"adaptive selects {selection.adaptive}; entropy-gated selects {selection.gated}",
        "Offline estimates ms/batch: "
        + ", ".join(f"{name}={c.estimated_makespan_ms:.3f}" for name, c in candidates.items()),
        f"main ranking agreement={estimated_order == simulated_order}; "
        f"estimated={estimated_order}; simulated={simulated_order}",
        f"static worker-0 count={candidates['static'].worker_zero_count}/"
        f"{scenario.tasks_per_batch}; "
        f"round-robin worker-0 count={rr_count_text}; "
        f"local decoder={candidates['local'].decoder.tolist()}; "
        f"global decoder={candidates['global'].decoder.tolist()}",
        "",
        "policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,"
        "p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd",
    ]
    lines.extend(ranking_lines)
    labels = [
        ("round-robin", "round-robin"),
        ("static", "static"),
        ("local", "local"),
        ("global", "global"),
        (f"adaptive→{selection.adaptive}", "adaptive"),
        (f"entropy-gated→{selection.gated}", "entropy-gated"),
    ]
    for label, key in labels:
        metrics = evaluated[key]
        lines.append(
            f"{label},{mean_sd(metrics['makespan_ms'])},"
            f"{mean_sd(metrics['mean_completion_ms'])},"
            f"{mean_sd(metrics['p95_completion_ms'])},"
            f"{mean_sd(metrics['throughput_tasks_per_s'])}"
        )

    lines.extend(["", "paired difference (candidate − round-robin),metric,mean±sd"])
    comparisons = [
        ("entropy-gated", "entropy-gated"),
        ("adaptive", "adaptive"),
    ]
    metrics = ("makespan_ms", "mean_completion_ms", "p95_completion_ms", "throughput_tasks_per_s")
    for label, key in comparisons:
        for metric in metrics:
            difference = evaluated[key][metric] - evaluated["round-robin"][metric]
            lines.append(f"{label},{metric},{mean_sd(difference)}")
    difference = (
        evaluated["entropy-gated"]["makespan_ms"] - evaluated["adaptive"]["makespan_ms"]
    )
    lines.append(f"entropy-gated − adaptive,makespan_ms,{mean_sd(difference)}")
    lines.append("")
    return lines


def policy_costs(global_cost: PolicyCost) -> dict[str, PolicyCost]:
    return {
        "round-robin": PolicyCost(0.2, 0.0, 0.01, 0.05),
        "static": PolicyCost(0.4, 0.0, 0.01, 0.05),
        "local": PolicyCost(0.5, 0.05, 0.02, 0.05),
        "global": global_cost,
    }


def coarse_scenario(name: str, global_cost: PolicyCost) -> Scenario:
    """Four equiprobable types; L=(0,0,1,1), and G=T."""
    joint = np.zeros((4, 2, 4), dtype=np.float64)
    types = np.arange(4)
    local = np.array([0, 0, 1, 1])
    joint[types, local, types] = 0.25
    service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
    return Scenario(name, joint, service, policy_costs(global_cost))


def independent_zero_information_scenario(name: str, global_cost: PolicyCost) -> Scenario:
    """T uniform; L=G is an independent nonconstant bit, so delta-I is zero."""
    joint = np.zeros((4, 2, 2), dtype=np.float64)
    joint[:, 0, 0] = 0.125
    joint[:, 1, 1] = 0.125
    service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
    return Scenario(name, joint, service, policy_costs(global_cost))


def independent_cost_counterexample_scenario(name: str) -> Scenario:
    """Zero task information; lower included simulated-run cost beats RR."""
    base = independent_zero_information_scenario(name, PolicyCost(0.1, 0.0, 0.0, 0.01))
    costs = {
        "round-robin": PolicyCost(0.2, 0.0, 0.10, 0.05),
        "static": PolicyCost(0.4, 0.0, 0.10, 0.05),
        "local": PolicyCost(0.5, 5.0, 0.02, 0.05),
        "global": PolicyCost(0.1, 0.0, 0.0, 0.01),
    }
    return Scenario(name, base.joint_pmf, base.service_ms, costs)


def main() -> None:
    scenarios = [
        coarse_scenario("low-overhead", PolicyCost(1.0, 0.10, 0.05, 0.10)),
        coarse_scenario("high-overhead", PolicyCost(5.0, 2.0, 0.50, 0.20)),
        independent_zero_information_scenario(
            "independent-zero-information", PolicyCost(5.0, 2.0, 0.50, 0.20)
        ),
        independent_cost_counterexample_scenario("zero-information-cost-counterexample"),
    ]
    lines = [
        "Two-worker distributed-assignment simulator",
        "32 batches × 20,000 tasks; common random support rows across policies",
        "Times are ms; throughput is tasks/s; mean±sd is across batches",
        "Offline PMF/service/cost estimates only; no evaluation-based controller selection",
        "Negative latency differences favor the candidate; "
        "positive throughput differences favor it",
        "",
    ]
    for scenario in scenarios:
        lines.extend(run_scenario(scenario))
    output = "\n".join(lines).rstrip() + "\n"
    RESULTS.mkdir(exist_ok=True)
    (RESULTS / "distributed_assignment_simulator.txt").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
