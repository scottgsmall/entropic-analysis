"""Vectorized numerical check for the two-task DistributedAssignment example.

Lean proves the exact information and cost statements. This script independently
cross-checks direct KL mutual information against the entropy identity, the exact
log(2) augmentation gain, net-benefit arithmetic, and the beta=kappa=2 hypotheses.
These are floating-point consistency checks, not proofs or hardware measurements.

Usage: scripts/.venv/bin/python scripts/distributed_assignment_example.py
"""
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"


def entropy_rows(probabilities: np.ndarray) -> np.ndarray:
    """Shannon entropy in nats along the last axis, with 0 log 0 = 0."""
    p = np.asarray(probabilities, dtype=np.float64)
    logp = np.zeros_like(p)
    np.log(p, out=logp, where=p > 0)
    return -np.sum(np.where(p > 0, p * logp, 0.0), axis=-1)


def main() -> None:
    weights = np.full(2, 0.5, dtype=np.float64)
    target = np.array([0, 1], dtype=np.int64)
    local = np.zeros(2, dtype=np.int64)
    global_observation = target.copy()

    # Cases: local observation/assignment, augmented observation, global assignment.
    # Binary pairs are encoded as 2*local + global; all codes are in [0, 3].
    codes = np.array([
        local,
        local,
        2 * local + global_observation,
        global_observation,
    ], dtype=np.int64)
    names = np.array([
        "local observation",
        "local assignment",
        "augmented observation",
        "global assignment",
    ])

    case_count = codes.shape[0]
    case_index = np.arange(case_count)[:, None]
    target_index = np.broadcast_to(target, codes.shape)
    weight_index = np.broadcast_to(weights, codes.shape)

    # Native indexed accumulation forms every joint distribution without Python loops.
    joint = np.zeros((case_count, 2, 4), dtype=np.float64)
    np.add.at(joint, (case_index, target_index, codes), weight_index)
    target_prob = joint.sum(axis=2)
    observation_prob = joint.sum(axis=1)

    product_of_marginals = target_prob[:, :, None] * observation_prob[:, None, :]
    positive = joint > 0
    ratio = np.divide(joint, product_of_marginals, out=np.ones_like(joint), where=positive)
    direct_mi = np.sum(np.where(positive, joint * np.log(ratio), 0.0), axis=(1, 2))
    entropy_mi = (
        entropy_rows(target_prob)
        + entropy_rows(observation_prob)
        - entropy_rows(joint.reshape(case_count, -1))
    )
    np.testing.assert_allclose(direct_mi, entropy_mi, rtol=0, atol=1e-14)
    np.testing.assert_allclose(
        direct_mi, [0.0, 0.0, np.log(2.0), np.log(2.0)], rtol=0, atol=1e-14
    )
    information_gain = direct_mi[2] - direct_mi[0]
    np.testing.assert_allclose(information_gain, np.log(2.0), rtol=0, atol=1e-14)

    # Rows: baseline, expensive distributed, cheap distributed.
    execution_costs = np.array([[2.0, 2.0], [1.0, 1.0], [1.0, 1.0]])
    utilities = np.zeros((3, 2), dtype=np.float64)
    overhead_components = np.array([
        [0.0, 0.0, 0.0],
        [1.0, 1.0, 0.0],
        [0.5, 0.0, 0.0],
    ])
    expected_execution = execution_costs @ weights
    expected_utility = utilities @ weights
    total_overhead = overhead_components.sum(axis=1)
    net_value = expected_utility - expected_execution - total_overhead
    net_benefit = net_value[1:] - net_value[0]
    utility_gain = expected_utility[1:] - expected_utility[0]
    execution_savings = expected_execution[0] - expected_execution[1:]
    overhead_increment = total_overhead[1:] - total_overhead[0]

    np.testing.assert_allclose(expected_execution, [2.0, 1.0, 1.0], rtol=0, atol=1e-14)
    np.testing.assert_allclose(expected_utility, [0.0, 0.0, 0.0], rtol=0, atol=1e-14)
    np.testing.assert_allclose(total_overhead, [0.0, 2.0, 0.5], rtol=0, atol=1e-14)
    np.testing.assert_allclose(net_value, [-2.0, -3.0, -1.5], rtol=0, atol=1e-14)
    np.testing.assert_allclose(net_benefit, [-1.0, 0.5], rtol=0, atol=1e-14)
    np.testing.assert_allclose(execution_savings, [1.0, 1.0], rtol=0, atol=1e-14)
    np.testing.assert_allclose(overhead_increment, [2.0, 0.5], rtol=0, atol=1e-14)
    assert overhead_increment[1] < utility_gain[1] + execution_savings[1]

    beta = 2.0
    kappa = 2.0
    assert execution_savings[0] <= beta * information_gain
    assert kappa * information_gain <= overhead_increment[0]
    assert beta <= kappa
    assert utility_gain[0] <= 0.0
    assert net_benefit[0] <= 0.0

    lines = [
        "Two-task DistributedAssignment numerical check (natural logs)",
        "case,mutual_information_nats",
    ]
    lines.extend(
        f"{name},{mi:.12f}" for name, mi in zip(names, direct_mi)
    )
    lines.extend([
        f"max |direct KL MI - entropy-identity MI|: {np.max(np.abs(direct_mi - entropy_mi)):.3e}",
        f"augmentation information gain: {information_gain:.12f}",
        f"log 2 closed form: {np.log(2.0):.12f}",
        f"net value [baseline, expensive, cheap]: {net_value}",
        f"net benefit [expensive, cheap]: {net_benefit}",
        f"execution savings [expensive, cheap]: {execution_savings}",
        f"overhead increment [expensive, cheap]: {overhead_increment}",
        f"beta=kappa=2: savings={execution_savings[0]:.12f} <= "
        f"beta*info={beta * information_gain:.12f}; "
        f"kappa*info={kappa * information_gain:.12f} <= "
        f"overhead={overhead_increment[0]:.12f}",
        "Costs are normalized toy units, not physical hardware measurements.",
        "PASS: all numerical assertions satisfied",
    ])
    output = "\n".join(lines) + "\n"
    RESULTS.mkdir(exist_ok=True)
    (RESULTS / "distributed_assignment_example.txt").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
