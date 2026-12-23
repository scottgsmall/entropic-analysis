"""Vectorized numerical check for the four-task EntropyAI example.

The Lean file proves exact accuracies and endpoint theorems. This script
cross-checks:
  1. expected surprisal = Shannon entropy of the output distribution;
  2. mutual information computed directly = H(Y) + H(pred) - H(Y, pred);
  3. accuracy and information efficiency orderings for four predictors;
  4. an always-wrong invertible predictor has full MI but zero accuracy.
These are consistency checks with closed-form anchors, not independent proofs.

Usage: scripts/.venv/bin/python scripts/ai_entropy_toy_model.py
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
    weights = np.full(4, 0.25, dtype=np.float64)
    target = np.array([0, 0, 1, 1], dtype=np.int64)
    names = np.array([
        "constant baseline", "small model", "perfect model", "always-wrong flip",
    ])
    predictions = np.array([
        [0, 0, 0, 0],
        [0, 1, 1, 1],
        [0, 0, 1, 1],
        [1, 1, 0, 0],
    ], dtype=np.int64)
    # Normalized toy score units only; these are not physical hardware costs.
    costs = np.array([
        [1.0, 0.0, 0.0],
        [3.0, 1.0, 0.0],
        [15.0, 3.0, 2.0],
        [1.0, 0.0, 0.0],
    ], dtype=np.float64)

    model_count = predictions.shape[0]
    model_index = np.arange(model_count)[:, None]
    target_index = np.broadcast_to(target, predictions.shape)
    weight_index = np.broadcast_to(weights, predictions.shape)

    # Joint counts use native NumPy indexed accumulation, not Python loops.
    joint = np.zeros((model_count, 2, 2), dtype=np.float64)
    np.add.at(joint, (model_index, target_index, predictions), weight_index)
    target_prob = joint.sum(axis=2)
    prediction_prob = joint.sum(axis=1)

    accuracy = np.sum(weight_index * (predictions == target_index), axis=1)
    total_cost = costs.sum(axis=1)
    accuracy_efficiency = accuracy / total_cost

    selected_output_prob = np.take_along_axis(prediction_prob, predictions, axis=1)
    expected_surprisal = -np.sum(weight_index * np.log(selected_output_prob), axis=1)
    output_entropy = entropy_rows(prediction_prob)
    np.testing.assert_allclose(expected_surprisal, output_entropy, rtol=0, atol=1e-14)

    product_of_marginals = target_prob[:, :, None] * prediction_prob[:, None, :]
    positive = joint > 0
    ratio = np.divide(joint, product_of_marginals, out=np.ones_like(joint), where=positive)
    direct_mi = np.sum(np.where(positive, joint * np.log(ratio), 0.0), axis=(1, 2))
    entropy_mi = (
        entropy_rows(target_prob)
        + entropy_rows(prediction_prob)
        - entropy_rows(joint.reshape(model_count, 4))
    )
    np.testing.assert_allclose(direct_mi, entropy_mi, rtol=0, atol=1e-14)

    small_mi_closed_form = (
        0.25 * np.log(2.0) + 0.25 * np.log(2.0 / 3.0) + 0.5 * np.log(4.0 / 3.0)
    )
    np.testing.assert_allclose(accuracy, [0.5, 0.75, 1.0, 0.0], rtol=0, atol=1e-15)
    np.testing.assert_allclose(
        direct_mi,
        [0.0, small_mi_closed_form, np.log(2.0), np.log(2.0)],
        rtol=0,
        atol=1e-14,
    )

    information_efficiency = direct_mi / total_cost
    assert accuracy_efficiency[0] > accuracy_efficiency[1]
    assert accuracy_efficiency[1] > accuracy_efficiency[2]
    assert information_efficiency[1] > information_efficiency[2]
    assert information_efficiency[3] > information_efficiency[1]
    assert accuracy[3] == 0.0

    lines = [
        "Four-task EntropyAI numerical check (natural logs)",
        "model,accuracy,mutual_information_nats,total_cost,accuracy_per_cost,information_per_cost",
    ]
    lines.extend(
        f"{name},{acc:.12f},{mi:.12f},{cost:.12f},{acc_eff:.12f},{info_eff:.12f}"
        for name, acc, mi, cost, acc_eff, info_eff in zip(
            names, accuracy, direct_mi, total_cost, accuracy_efficiency, information_efficiency
        )
    )
    lines.extend([
        f"max |expected surprisal - Shannon entropy|: {np.max(np.abs(expected_surprisal - output_entropy)):.3e}",
        f"max |direct MI - entropy-identity MI|: {np.max(np.abs(direct_mi - entropy_mi)):.3e}",
        f"small-model MI closed form: {small_mi_closed_form:.12f}",
        "Costs are normalized toy score units, not physical hardware measurements.",
        "WARNING: always-wrong flip wins MI/cost despite zero accuracy; MI is not task utility.",
        "PASS: all numerical assertions satisfied",
    ])
    output = "\n".join(lines) + "\n"
    RESULTS.mkdir(exist_ok=True)
    (RESULTS / "ai_entropy_toy_model.txt").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
