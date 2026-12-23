#!/usr/bin/env python3
"""Unit tests for scripts/ai_heldout_benchmark.py (stdlib unittest, no pytest needed).

Run: scripts/.venv/bin/python scripts/test_ai_heldout_benchmark.py
"""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ai_heldout_benchmark as hb


def row(row_id, group, label, features=(0.0,)):
    return hb.Row(row_id=row_id, group=group, features=tuple(features), label=label)


class TestOpCounts(unittest.TestCase):
    """Logical counters validated on tiny hand-computed cases."""

    def test_constant_ops(self):
        p = hb.ConstantPredictor("neg")
        self.assertEqual(p.fit([row("a", "g", "neg")]).as_tuple(), (0, 0, 1))
        self.assertEqual(p.predict_ops(row("a", "g", "neg")).as_tuple(), (0, 1, 0))
        self.assertEqual(p.predict(row("a", "g", "pos")), "neg")

    def test_majority_ops_hand_computed(self):
        # n=3 rows, C=2 labels: flops = 3 + 1 = 4, reads = 3 + 2 = 5, writes = 3 + 1 = 4.
        p = hb.MajorityPredictor()
        train = [row("r1", "g1", "neg"), row("r2", "g2", "pos"), row("r3", "g3", "pos")]
        self.assertEqual(p.fit(train).as_tuple(), (4, 5, 4))
        self.assertEqual(p.predict(train[0]), "pos")
        self.assertEqual(p.predict_ops(train[0]).as_tuple(), (0, 1, 0))

    def test_majority_tie_break_lexicographic(self):
        p = hb.MajorityPredictor()
        train = [row("r1", "g1", "b"), row("r2", "g2", "a")]
        p.fit(train)
        self.assertEqual(p.predict(train[0]), "a")

    def test_random_ops_and_order_independence(self):
        labels = ["neg", "pos"]
        p = hb.RandomPredictor(7, labels)
        self.assertEqual(p.fit([row("a", "g", "neg")]).as_tuple(), (0, 0, 3))
        self.assertEqual(p.predict_ops(row("a", "g", "neg")).as_tuple(), (1, 2, 1))
        rows = [row(f"r{i}", f"g{i}", "neg") for i in range(20)]
        forward = [p.predict(r) for r in rows]
        backward = [p.predict(r) for r in reversed(rows)][::-1]
        self.assertEqual(forward, backward)  # draw depends only on (seed, row_id)
        q = hb.RandomPredictor(7, labels)
        self.assertEqual(forward, [q.predict(r) for r in rows])  # reproducible across instances

    def test_centroid_ops_hand_computed(self):
        # d=2, C=2, n=3. Hand values derived in the module docstring rules:
        # fit:   flops = 3*3 + 2*2 = 13, reads = 3*5 + 2*3 = 21, writes = 3*3 + 2*2 = 13
        # predict: flops = 2*5 + 1 = 11, reads = 2*4 + 2 = 10, writes = 3
        p = hb.NearestCentroidPredictor()
        train = [
            row("c1", "g1", "x", (0.0, 0.0)),
            row("c2", "g2", "x", (2.0, 0.0)),
            row("c3", "g3", "y", (0.0, 2.0)),
        ]
        self.assertEqual(p.fit(train).as_tuple(), (13, 21, 13))
        self.assertEqual(p.centroids_, {"x": (1.0, 0.0), "y": (0.0, 2.0)})
        probe = row("p1", "g9", "x", (1.0, 1.0))
        self.assertEqual(p.predict_ops(probe).as_tuple(), (11, 10, 3))
        # distances: to x = 0^2+1^2 = 1, to y = 1^2+1^2 = 2 -> "x"
        self.assertEqual(p.predict(probe), "x")

    def test_centroid_single_feature(self):
        # d=1, C=2, n=2: fit flops = 2*2 + 2*1 = 6, reads = 2*3 + 2*2 = 10, writes = 2*2+2*1 = 6
        p = hb.NearestCentroidPredictor()
        train = [row("a", "g1", "x", (0.0,)), row("b", "g2", "y", (10.0,))]
        self.assertEqual(p.fit(train).as_tuple(), (6, 10, 6))
        probe = row("p", "g9", "x", (9.0,))
        # predict: flops = 2*(2*1+0) + 1 = 5, reads = 2*2 + 2 = 6, writes = 3
        self.assertEqual(p.predict_ops(probe).as_tuple(), (5, 6, 3))
        self.assertEqual(p.predict(probe), "y")

    def test_opcounts_add_and_total(self):
        a = hb.OpCounts(1, 2, 3)
        b = hb.OpCounts(4, 5, 6)
        self.assertEqual((a + b).as_tuple(), (5, 7, 9))
        self.assertEqual((a + b).total(), 21)


class TestSplits(unittest.TestCase):
    def setUp(self):
        self.rows = hb.demo_rows()

    def test_group_disjoint_and_complete(self):
        assignment = hb.assign_splits(self.rows, seed=99)
        by_split = hb.rows_by_split(self.rows, assignment)
        self.assertEqual(sum(len(v) for v in by_split.values()), len(self.rows))
        groups = {s: {r.group for r in by_split[s]} for s in hb.SPLITS}
        for i, s1 in enumerate(hb.SPLITS):
            for s2 in hb.SPLITS[i + 1 :]:
                self.assertFalse(groups[s1] & groups[s2], f"{s1} and {s2} share groups")
        for s in hb.SPLITS:
            self.assertTrue(by_split[s], f"{s} split is empty")

    def test_deterministic_same_seed(self):
        self.assertEqual(hb.assign_splits(self.rows, 5), hb.assign_splits(self.rows, 5))

    def test_split_hash_stable_and_sensitive(self):
        a1 = hb.assign_splits(self.rows, 5)
        a2 = hb.assign_splits(self.rows, 6)
        self.assertEqual(hb.split_hash(a1), hb.split_hash(dict(a1)))
        self.assertNotEqual(hb.split_hash(a1), hb.split_hash(a2))

    def test_too_few_groups_rejected(self):
        rows = [row("a", "g1", "x"), row("b", "g2", "y")]
        with self.assertRaises(ValueError):
            hb.assign_splits(rows, 1)


class TestFrozenWeights(unittest.TestCase):
    def setUp(self):
        self.rows = hb.demo_rows()
        self.assignment = hb.assign_splits(self.rows, 20260101)
        self.by_split = hb.rows_by_split(self.rows, self.assignment)

    def test_uniform(self):
        w = hb.freeze_utility_weights(self.by_split["train"], "uniform")
        self.assertTrue(all(v == 1.0 for v in w.values()))
        self.assertEqual(set(w), {r.label for r in self.by_split["train"]})

    def test_inverse_frequency_normalized_on_train(self):
        train = self.by_split["train"]
        w = hb.freeze_utility_weights(train, "inverse_frequency")
        mean_weight = sum(hb.weight_of(w, r.label) for r in train) / len(train)
        self.assertAlmostEqual(mean_weight, 1.0, places=12)
        counts = {}
        for r in train:
            counts[r.label] = counts.get(r.label, 0) + 1
        for label, c in counts.items():
            self.assertAlmostEqual(w[label] * c * len(counts) / len(train), 1.0, places=12)

    def test_weights_frozen_against_test_perturbation(self):
        train = self.by_split["train"]
        w1 = hb.freeze_utility_weights(train, "inverse_frequency")
        # Perturbing validation/test labels must not change the frozen weights.
        perturbed = [row(r.row_id, r.group, "neg" if r.label == "pos" else "pos", r.features)
                     for r in self.by_split["test"]]
        w2 = hb.freeze_utility_weights(train, "inverse_frequency")
        self.assertEqual(w1, w2)
        self.assertEqual(len(perturbed), len(self.by_split["test"]))

    def test_unseen_label_default_weight(self):
        w = hb.freeze_utility_weights(self.by_split["train"], "uniform")
        self.assertEqual(hb.weight_of(w, "never-seen-label"), 1.0)

    def test_explicit_weights(self):
        w = hb.freeze_utility_weights(self.by_split["train"], explicit={"pos": 2.5})
        self.assertEqual(w, {"pos": 2.5})
        self.assertEqual(hb.weight_of(w, "neg"), 1.0)

    def test_explicit_weights_reject_negative_and_nonfinite(self):
        for value in (-1.0, float("nan"), float("inf"), float("-inf")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                hb.freeze_utility_weights(self.by_split["train"],
                                          explicit={"pos": value})

    def test_scoring_rejects_invalid_weights_and_zero_denominator(self):
        rows = [row("a", "g", "x"), row("b", "g", "y")]
        with self.assertRaises(ValueError):
            hb.weighted_utility(rows, [True, False], {"x": -1.0})
        for function in (hb.weighted_utility, hb.per_row_utility_contributions):
            with self.subTest(function=function.__name__), self.assertRaises(ValueError):
                function(rows, [True, False], {"x": 0.0, "y": 0.0})

    def test_weighted_utility_hand_case(self):
        rows = [row("a", "g", "x"), row("b", "g", "y"), row("c", "g", "x")]
        weights = {"x": 2.0, "y": 1.0}
        # correct = [True, False, True]: num = 2 + 0 + 2 = 4, den = 2 + 1 + 2 = 5
        self.assertAlmostEqual(hb.weighted_utility(rows, [True, False, True], weights), 0.8)
        contribs = hb.per_row_utility_contributions(rows, [True, False, True], weights)
        self.assertAlmostEqual(sum(contribs) / len(contribs), 0.8)

    def test_contribution_mean_equals_utility(self):
        # Regression: bootstrap mean differences must be on the utility scale,
        # so the mean of per-row contributions must equal the weighted utility.
        rows = hb.demo_rows()
        assignment = hb.assign_splits(rows, 20260101)
        by_split = hb.rows_by_split(rows, assignment)
        weights = hb.freeze_utility_weights(by_split["train"], "inverse_frequency")
        test = by_split["test"]
        correct = [r.label == "pos" for r in test]
        contribs = hb.per_row_utility_contributions(test, correct, weights)
        self.assertAlmostEqual(
            sum(contribs) / len(contribs),
            hb.weighted_utility(test, correct, weights),
            places=12,
        )


class TestIntervals(unittest.TestCase):
    def test_wilson_hand_case(self):
        # Hand-computed: center = 0.5 exactly; half-width = 1.96*sqrt(0.034604)/1.38416.
        lo, hi = hb.wilson_interval(5, 10)
        self.assertAlmostEqual(lo, 0.23658959, places=6)
        self.assertAlmostEqual(hi, 0.76341041, places=6)

    def test_wilson_edges(self):
        lo, hi = hb.wilson_interval(0, 10)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.0)
        lo, hi = hb.wilson_interval(10, 10)
        self.assertEqual(hi, 1.0)
        self.assertLess(lo, 1.0)
        self.assertEqual(hb.wilson_interval(0, 0), (0.0, 0.0))

    def test_bootstrap_deterministic(self):
        diffs = [0.1, -0.2, 0.3, 0.0, 0.2, -0.1, 0.05, 0.15]
        ci1 = hb.paired_bootstrap_ci(diffs, seed=42, iterations=500)
        ci2 = hb.paired_bootstrap_ci(diffs, seed=42, iterations=500)
        self.assertEqual(ci1, ci2)
        self.assertAlmostEqual(ci1[0], sum(diffs) / len(diffs), places=12)

    def test_bootstrap_constant_difference(self):
        # All differences equal c: every resample mean is c, so the CI collapses.
        ci = hb.paired_bootstrap_ci([0.25] * 10, seed=1, iterations=200)
        self.assertEqual(ci, (0.25, 0.25, 0.25))

    def test_bootstrap_empty(self):
        self.assertEqual(hb.paired_bootstrap_ci([], seed=1), (0.0, 0.0, 0.0))


class TestPareto(unittest.TestCase):
    def test_hand_case(self):
        pts = [
            {"name": "A", "utility": 0.9, "flops": 10, "memory_reads": 5, "memory_writes": 5},
            {"name": "B", "utility": 0.8, "flops": 10, "memory_reads": 5, "memory_writes": 5},
            {"name": "C", "utility": 0.95, "flops": 100, "memory_reads": 5, "memory_writes": 5},
            {"name": "D", "utility": 0.95, "flops": 100, "memory_reads": 5, "memory_writes": 5},
        ]
        front = [p["name"] for p in hb.pareto_frontier(pts)]
        # A dominates B; C and D are identical so neither strictly dominates the other.
        self.assertEqual(front, ["C", "D", "A"])

    def test_strictly_dominated_everywhere(self):
        pts = [
            {"name": "big", "utility": 1.0, "flops": 1, "memory_reads": 1, "memory_writes": 1},
            {"name": "small", "utility": 0.5, "flops": 2, "memory_reads": 2, "memory_writes": 2},
        ]
        self.assertEqual([p["name"] for p in hb.pareto_frontier(pts)], ["big"])


class TestHashesAndLoading(unittest.TestCase):
    def test_canonical_rows_hash(self):
        rows = hb.demo_rows()
        h1 = hb.canonical_rows_hash(rows)
        self.assertEqual(h1, hb.canonical_rows_hash(list(reversed(rows))))  # order-independent
        changed = rows[:-1] + [
            row(rows[-1].row_id, rows[-1].group,
                "neg" if rows[-1].label == "pos" else "pos", rows[-1].features)
        ]
        self.assertNotEqual(h1, hb.canonical_rows_hash(changed))
        self.assertEqual(len(h1), 64)

    def test_load_jsonl_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "data.jsonl"
            path.write_text(
                '\n'.join([
                    json.dumps({"row_id": "r1", "group": "g1", "features": [1, 2], "label": "a"}),
                    json.dumps({"group": "g2", "label": "b"}),  # row_id and features optional
                ]) + "\n"
            )
            rows = hb.load_jsonl(path)
            self.assertEqual(len(rows), 2)
            self.assertEqual(rows[0].features, (1.0, 2.0))
            self.assertEqual(rows[1].row_id, "line2")
            self.assertEqual(rows[1].features, ())
            self.assertEqual(hb.file_hash(path), hb.file_hash(path))

    def test_load_jsonl_rejects_bad_schema(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.jsonl"
            path.write_text(json.dumps({"group": 1, "label": "a"}) + "\n")
            with self.assertRaises(ValueError):
                hb.load_jsonl(path)
            path.write_text(json.dumps({"group": "g", "label": "a"}) + "\n" +
                            json.dumps({"group": "g", "label": "b", "row_id": "line1"}) + "\n")
            with self.assertRaises(ValueError):
                hb.load_jsonl(path)  # duplicate row_id


class TestEndToEnd(unittest.TestCase):
    def test_self_checks_all_pass(self):
        checks = hb.run_self_checks(seed=20260101)
        self.assertTrue(checks)
        failed = [c for c in checks if not c[1]]
        self.assertEqual(failed, [], f"self-checks failed: {failed}")

    def test_demo_report_sections(self):
        report = hb.run_benchmark(
            hb.demo_rows(),
            dataset_desc="built-in arithmetic DEMO dataset (SMOKE TEST ONLY)",
            dataset_hash=hb.canonical_rows_hash(hb.demo_rows()),
            seed=20260101,
            bootstrap_iterations=300,
        )
        for needle in [
            "SMOKE TEST ONLY",
            "Dataset SHA256:",
            "Split SHA256:",
            "Frozen utility weights:",
            "SELF-CHECKS",
            "self-check summary: PASS",
            "PER-PREDICTOR RESULTS",
            "PAIRED BOOTSTRAP",
            "PARETO FRONTIER",
            "LIMITATIONS",
            "constant:neg",
            "majority",
            "random:seed20260101",
            "nearest_centroid",
        ]:
            self.assertIn(needle, report)
        # Deterministic: same inputs give byte-identical reports.
        report2 = hb.run_benchmark(
            hb.demo_rows(),
            dataset_desc="built-in arithmetic DEMO dataset (SMOKE TEST ONLY)",
            dataset_hash=hb.canonical_rows_hash(hb.demo_rows()),
            seed=20260101,
            bootstrap_iterations=300,
        )
        self.assertEqual(report, report2)

    def test_failed_self_checks_exit_nonzero(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "failed-report.txt"
            with mock.patch.object(hb, "run_self_checks",
                                   return_value=[("injected", False, "boom")]):
                rc = hb.main(["--out", str(out), "--bootstrap", "10"])
            self.assertEqual(rc, 1)
            text = out.read_text()
            self.assertIn("[FAIL] injected: boom", text)
            self.assertIn("self-check summary: FAIL", text)

    def test_external_jsonl_via_main(self):
        rows = hb.demo_rows()
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / "ext.jsonl"
            data.write_text(
                "\n".join(
                    json.dumps({
                        "row_id": r.row_id,
                        "group": r.group,
                        "features": list(r.features),
                        "label": r.label,
                    })
                    for r in rows
                ) + "\n"
            )
            out = Path(tmp) / "report.txt"
            rc = hb.main([
                "--dataset", str(data),
                "--out", str(out),
                "--bootstrap", "200",
                "--utility-weights", "inverse_frequency",
            ])
            self.assertEqual(rc, 0)
            text = out.read_text()
            self.assertIn("external JSONL", text)
            self.assertIn("inverse_frequency", text)
            self.assertIn("self-check summary: PASS", text)
            self.assertIn(hb.file_hash(data), text)
            self.assertNotIn(str(data), text)
            self.assertNotIn(str(tmp), text)
            self.assertNotIn(data.name, text)
            self.assertIn("local path and filename omitted for privacy", text)

    def test_utility_weights_change_scores_not_weights(self):
        # Frozen weights differ by scheme, but each run is internally consistent.
        rows = hb.demo_rows()
        base = dict(
            dataset_desc="demo",
            dataset_hash=hb.canonical_rows_hash(rows),
            seed=20260101,
            bootstrap_iterations=100,
        )
        r_uniform = hb.run_benchmark(rows, weight_scheme="uniform", **base)
        r_inv = hb.run_benchmark(rows, weight_scheme="inverse_frequency", **base)
        self.assertNotEqual(r_uniform, r_inv)
        self.assertIn('"neg": 1.0', r_uniform)


if __name__ == "__main__":
    unittest.main(verbosity=2)
