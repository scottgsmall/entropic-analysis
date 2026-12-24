#!/usr/bin/env python3
"""Unit tests for distributed_assignment_simulator.py (stdlib unittest).

Run: scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py
"""
from __future__ import annotations

import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

import distributed_assignment_simulator as sim


LOW_COST = sim.PolicyCost(1.0, 0.10, 0.05, 0.10)
HIGH_COST = sim.PolicyCost(5.0, 2.0, 0.50, 0.20)


def small(scenario: sim.Scenario) -> sim.Scenario:
    return replace(scenario, tasks_per_batch=100, batches=4, seed=12345)


class InformationTests(unittest.TestCase):
    def test_coarse_observation_closed_forms(self) -> None:
        info = sim.information(sim.coarse_scenario("coarse", LOW_COST))
        self.assertAlmostEqual(info.h_target, np.log(4.0), places=12)
        self.assertAlmostEqual(info.h_local, np.log(2.0), places=12)
        self.assertAlmostEqual(info.mi_local, np.log(2.0), places=12)
        self.assertAlmostEqual(info.mi_pair, np.log(4.0), places=12)
        self.assertAlmostEqual(info.delta, np.log(2.0), places=12)

    def test_independent_nonconstant_observation_has_zero_information(self) -> None:
        info = sim.information(sim.independent_zero_information_scenario("independent", HIGH_COST))
        self.assertAlmostEqual(info.h_target, np.log(4.0), places=12)
        self.assertAlmostEqual(info.h_local, np.log(2.0), places=12)
        self.assertAlmostEqual(info.mi_local, 0.0, places=12)
        self.assertAlmostEqual(info.mi_pair, 0.0, places=12)
        self.assertAlmostEqual(info.delta, 0.0, places=12)

    def test_deterministic_target_has_zero_entropy(self) -> None:
        joint = np.zeros((4, 2, 2), dtype=np.float64)
        joint[0, 0, 0] = 0.5
        joint[0, 1, 1] = 0.5
        service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
        scenario = sim.Scenario("deterministic", joint, service, sim.policy_costs(LOW_COST))
        info = sim.information(scenario)
        self.assertAlmostEqual(info.h_target, 0.0, places=12)
        self.assertAlmostEqual(info.h_local, np.log(2.0), places=12)
        self.assertAlmostEqual(info.delta, 0.0, places=12)

    def test_constant_observation_has_zero_entropy_and_information(self) -> None:
        joint = np.zeros((4, 2, 2), dtype=np.float64)
        joint[:, 0, 0] = 0.25
        service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
        scenario = sim.Scenario("constant", joint, service, sim.policy_costs(LOW_COST))
        info = sim.information(scenario)
        self.assertAlmostEqual(info.h_target, np.log(4.0), places=12)
        self.assertAlmostEqual(info.h_local, 0.0, places=12)
        self.assertAlmostEqual(info.mi_local, 0.0, places=12)
        self.assertAlmostEqual(info.mi_pair, 0.0, places=12)
        self.assertAlmostEqual(info.delta, 0.0, places=12)


class ControllerTests(unittest.TestCase):
    def test_low_overhead_admits_global(self) -> None:
        scenario = small(sim.coarse_scenario("low", LOW_COST))
        candidates = sim.build_candidates(scenario)
        selection = sim.select_controllers(candidates, sim.information(scenario))
        self.assertTrue(selection.global_admitted)
        self.assertEqual(selection.adaptive, "global")
        self.assertEqual(selection.gated, "global")
        self.assertGreater(selection.global_benefit_ms, 0.0)

    def test_high_overhead_rejects_global(self) -> None:
        scenario = small(sim.coarse_scenario("high", HIGH_COST))
        candidates = sim.build_candidates(scenario)
        selection = sim.select_controllers(candidates, sim.information(scenario))
        self.assertFalse(selection.global_admitted)
        self.assertNotEqual(selection.adaptive, "global")
        self.assertNotEqual(selection.gated, "global")
        self.assertLess(selection.global_benefit_ms, 0.0)

    def test_benefit_is_a_per_batch_makespan_difference(self) -> None:
        scenario = small(sim.coarse_scenario("units", LOW_COST))
        candidates = sim.build_candidates(scenario)
        selection = sim.select_controllers(candidates, sim.information(scenario))
        incumbent = min(
            (candidates[name] for name in ("round-robin", "static", "local")),
            key=lambda candidate: candidate.estimated_makespan_ms,
        )
        expected = incumbent.estimated_makespan_ms - candidates["global"].estimated_makespan_ms
        self.assertAlmostEqual(selection.global_benefit_ms, expected, places=12)

    def test_zero_information_gate_can_reject_a_lower_cost_policy(self) -> None:
        """Document that the delta-I gate is a heuristic, not an optimality theorem."""
        scenario = small(sim.independent_cost_counterexample_scenario("gate"))
        candidates = sim.build_candidates(scenario)
        info = sim.information(scenario)
        selection = sim.select_controllers(candidates, info)
        self.assertAlmostEqual(info.delta, 0.0, places=12)
        self.assertGreater(selection.global_benefit_ms, 0.0)
        self.assertEqual(selection.adaptive, "global")
        self.assertEqual(selection.gated, "round-robin")
        self.assertFalse(selection.global_admitted)


class SimulationTests(unittest.TestCase):
    def test_accounting_and_reproducibility(self) -> None:
        scenario = small(sim.coarse_scenario("reproduce", LOW_COST))
        candidate = sim.build_candidates(scenario)["global"]
        rows = sim.sample_rows(scenario)
        support = sim.support(scenario)
        first = sim.simulate(scenario, candidate, rows, support)
        second = sim.simulate(scenario, candidate, rows, support)
        for metric in first:
            np.testing.assert_array_equal(first[metric], second[metric])
        np.testing.assert_allclose(
            first["makespan_ms"],
            first["max_completion_ms"] + candidate.cost.synchronization_ms,
            rtol=0,
            atol=1e-9,
        )
        self.assertTrue(np.all(first["throughput_tasks_per_s"] > 0.0))

    def test_common_random_numbers_depend_only_on_seed(self) -> None:
        scenario = small(sim.coarse_scenario("random", LOW_COST))
        np.testing.assert_array_equal(sim.sample_rows(scenario), sim.sample_rows(scenario))
        different = replace(scenario, seed=scenario.seed + 1)
        self.assertFalse(np.array_equal(sim.sample_rows(scenario), sim.sample_rows(different)))

    def test_identical_service_rows_remain_well_defined(self) -> None:
        base = small(sim.coarse_scenario("identical", LOW_COST))
        scenario = replace(base, service_ms=np.ones((2, 4), dtype=np.float64))
        candidates = sim.build_candidates(scenario)
        rows = sim.sample_rows(scenario)
        support = sim.support(scenario)
        for candidate in candidates.values():
            self.assertTrue(np.isfinite(candidate.estimated_makespan_ms))
            metrics = sim.simulate(scenario, candidate, rows, support)
            self.assertTrue(np.all(metrics["makespan_ms"] > 0.0))
        self.assertAlmostEqual(sim.information(scenario).delta, np.log(2.0), places=12)

    def test_local_decoder_matches_independent_brute_force(self) -> None:
        scenario = small(sim.coarse_scenario("brute-force", LOW_COST))
        candidate = sim.build_candidates(scenario)["local"]
        rows = sim.support(scenario)
        probability = rows["probability"]
        occupancy = scenario.service_ms[:, rows["type"]].T + candidate.cost.per_task_ms
        best = float("inf")
        for decoder in product((0, 1), repeat=int(rows["n_local"])):
            assigned = np.asarray(decoder)[rows["local"]]
            one_hot = np.eye(2)[assigned]
            loads = np.einsum("r,rw,rw->w", probability, one_hot, occupancy)
            estimate = (
                candidate.cost.assignment_ms
                + scenario.tasks_per_batch * loads.max()
                + candidate.cost.synchronization_ms
            )
            best = min(best, float(estimate))
        self.assertAlmostEqual(candidate.estimated_makespan_ms, best, places=12)

    def test_mean_field_estimates_track_simulated_means(self) -> None:
        scenario = replace(
            sim.coarse_scenario("mean-field", LOW_COST),
            tasks_per_batch=2000,
            batches=8,
            seed=777,
        )
        candidates = sim.build_candidates(scenario)
        rows = sim.sample_rows(scenario)
        support = sim.support(scenario)
        for candidate in candidates.values():
            metrics = sim.simulate(scenario, candidate, rows, support)
            simulated_mean = float(np.mean(metrics["makespan_ms"]))
            relative_error = abs(simulated_mean - candidate.estimated_makespan_ms)
            relative_error /= candidate.estimated_makespan_ms
            self.assertLess(relative_error, 0.10, candidate.name)

    def test_integer_counts_for_odd_and_singleton_batches(self) -> None:
        for task_count in (1, 3, 5, 21):
            with self.subTest(task_count=task_count):
                scenario = replace(
                    sim.coarse_scenario("integer-counts", LOW_COST),
                    tasks_per_batch=task_count,
                    batches=2,
                )
                candidates = sim.build_candidates(scenario)
                rows = sim.sample_rows(scenario)
                support = sim.support(scenario)
                round_robin = candidates["round-robin"]
                static = candidates["static"]
                expected_counts = np.array([
                    (task_count + 1) // 2,
                    task_count // 2,
                ])
                self.assertEqual(round_robin.worker_zero_count, expected_counts[0])
                self.assertEqual(round_robin.worker_zero_count_alt, expected_counts[1])
                rr_metrics = sim.simulate(scenario, round_robin, rows, support)
                static_metrics = sim.simulate(scenario, static, rows, support)
                np.testing.assert_allclose(
                    rr_metrics["worker_zero_tasks"], expected_counts, rtol=0, atol=0
                )
                np.testing.assert_allclose(
                    static_metrics["worker_zero_tasks"],
                    np.full(2, static.worker_zero_count),
                    rtol=0,
                    atol=0,
                )

                def estimate(candidate: sim.Candidate, count: int) -> float:
                    fraction = count / task_count
                    probability = support["probability"]
                    occupancy = sim.row_occupancy_ms(scenario, support, candidate.cost)
                    loads = np.array([
                        fraction * (probability @ occupancy[:, 0]),
                        (1.0 - fraction) * (probability @ occupancy[:, 1]),
                    ])
                    return float(
                        candidate.cost.assignment_ms
                        + task_count * loads.max()
                        + candidate.cost.synchronization_ms
                    )

                expected_rr = np.mean([
                    estimate(round_robin, int(count)) for count in expected_counts
                ])
                self.assertAlmostEqual(round_robin.estimated_makespan_ms, expected_rr, places=12)
                expected_static = estimate(static, static.worker_zero_count)
                self.assertAlmostEqual(static.estimated_makespan_ms, expected_static, places=12)

    def test_static_fraction_is_in_unit_interval(self) -> None:
        scenario = small(sim.coarse_scenario("fraction", LOW_COST))
        candidate = sim.build_candidates(scenario)["static"]
        self.assertGreaterEqual(candidate.fraction_worker_zero, 0.0)
        self.assertLessEqual(candidate.fraction_worker_zero, 1.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
