# Real Entropy and Prime-Spectrum Filtrations

**Scott G. Small**  
Curated public overview prepared with **Mistral Vibe**, Mistral AI. Original
module-level author headers are preserved.

## 1. Real measure and binary observables

`RealEntropy.realMeasure` is normalized Lebesgue measure on `[0,1]`. The binary
nat set records 1-bit positions, and `bitPrefix n` reveals the first `n` bits.

For `0 ≤ x < 1`, `RealEntropy.extropy_bitPrefix_eq` proves:

```text
extropy x (bitPrefix n) realMeasure = n · log 2.
```

**[Formal]** Because the Borel σ-algebra separates points and `realMeasure` is
non-atomic, `RealEntropy.entropy_eq_top` proves that total entropy at every real
is `⊤`. This is a statement about the chosen measure and σ-algebra, not a
ranking of mathematical complexity between real numbers.

## 2. Prime-reveal vacuity

For every `x` with nonempty prime spectrum and every `n ≥ 1`:

```text
extropy x (primeReveal x n) realMeasure = ⊤.
```

**[Formal]** `BitMeasure.extropy_primeReveal_eq_top`; see
`docs/negative-results/extropy-vacuity.md`. The fiber constrains infinitely many
independent bits. Prime-reveal extropy under this measure therefore cannot
distinguish finite from infinite spectra.

## 3. Plateau dichotomy

For `x ≤ 1`:

```text
primeReveal x n plateaus in finite time
    ↔ primeSpectrumOfReal x is finite.
```

**[Formal]** `PlateauDichotomy.primeReveal_plateau_iff_finite_spectrum`.
Positive-PMF extropy is bounded, so unbounded growth is not the correct signal.
See `docs/negative-results/plateau-and-extropy.md`.

## 4. Rational and Liouville examples

Eventual periodicity gives arithmetic classification theorems for rational
reals, including cofinite prime spectra under the stated hypotheses. **[Formal]**
The separate theorem `RealEntropy.primeSpectrumOfReal_liouville_infinite`
proves infinitude for the Liouville constant; its audited dependencies are only
standard logical axioms. **[Formal]**

## 5. e and π remain open

The theorems `eNatSet_superpolynomial_of_factorial` and
`piNatSetPrimeDivisorsInfinite` are **conditional** on the explicit open axioms
`factorial_partial_sum_linear_ones` and `piNatSet_superpolynomial`, respectively.
Those axioms and capstones live only in the opt-in `OpenProblems.lean` module;
the default root contains no axiom declarations. They are not unconditional
proofs for e or π. **[Open]**

See `docs/axiom-audit.md` and `papers/prime-spectra-status.md`.
