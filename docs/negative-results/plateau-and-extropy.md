# Correction: Plateau, Not Unbounded Extropy, Is the Signal

**Status: [Formal] / [Corrected]**

An earlier conjecture associated infinite prime spectra with unbounded extropy
growth. `PlateauDichotomy.extropy_bounded_of_positive_pmf` refutes that formulation:
under an all-positive PMF, extropy at `x` is bounded by `log((p x)⁻¹)` at every
stage.

The proved dichotomy is instead:

```text
primeReveal x n plateaus in finite time
    ↔ primeSpectrumOfReal x is finite
```

for `x ≤ 1`, by `PlateauDichotomy.primeReveal_plateau_iff_finite_spectrum`.

Thus finite spectra force eventual plateaus, while infinite spectra prevent a
finite-time plateau at the reference point. This theorem does not determine which
case holds for e−2 or π−3.
