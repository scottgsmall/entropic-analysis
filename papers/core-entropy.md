# Core Entropy Framework

**Scott G. Small**  
Curated overview prepared with **Mistral Vibe**, Mistral AI. Original papers
retain their existing attribution.

## 1. Definitions

For a measurable space with finite measure `μ`, a point `x`, and an observable
`f`, the repository defines:

```text
H(x)       = log (μ(univ) / μ([x]σ))
I_ex(x,f)  = log (μ(univ) / μ([x]f))
I_in(x,f)  = log (μ([x]f) / μ([x]σ))
```

Here `[x]σ` is the σ-algebra equivalence class and `[x]f = f⁻¹({f x})` is the
functional fiber. Under the hypotheses in `EntropyTheory.lean`:

```text
I_in(x,f) + I_ex(x,f) = H(x).
```

**[Formal]** This conservation identity is Lean-checked. Changing the
observable redistributes information between intropy and extropy without
changing total entropy.

## 2. Refinement

If `g = h ∘ f`, then `f` refines `g`: its fibers are no larger. Consequently,
revealing `f` reveals at least as much information as revealing `g`.

**[Formal]** `RealEntropy.extropy_le_of_refines` proves pointwise monotonicity.
`EntropyAI.lean` adds finite expected-surprisal and expected-extropy versions
under positive-fiber hypotheses.

Refinement increases information about the underlying point; it does not by
itself imply greater task utility.

## 3. Measure choice matters

Under normalized Lebesgue measure on `[0,1]`, singleton fibers have measure zero.
For every `x` with nonempty prime spectrum and every stage `n ≥ 1`:

```text
extropy x (primeReveal x n) realMeasure = ⊤.
```

**[Formal]** `BitMeasure.extropy_primeReveal_eq_top`. The observable constrains
infinitely many independent bits, so this signal is vacuous for distinguishing
finite from infinite spectra.

Atomic probability mass functions provide a different regime. With all-positive
weights, every fiber contains its point and has positive measure.

**[Formal]** `AtomicEntropy.extropy_ne_top_of_positive_pmf` proves finiteness.
This is a change of measure and observable regime, not a proof of prime-spectrum
infinitude.

## 4. Plateau rather than unbounded growth

An earlier conjecture associated infinite spectra with unbounded extropy growth.
That conjecture is **[Corrected]**: under an all-positive PMF, extropy at `x` is
bounded by `log((p x)⁻¹)` at every stage.

The proved distinction is plateau versus non-plateau. For `x ≤ 1`:

```text
primeReveal x n plateaus in finite time
    ↔ primeSpectrumOfReal x is finite.
```

**[Formal]** `PlateauDichotomy.primeReveal_plateau_iff_finite_spectrum`.

## 5. Complex entropy

The complex-entropy papers represent total entropy as magnitude and the
intropy/extropy split as phase. Arithmetic on these representations is
**[Formal]** where proved in `ComplexEntropyDefs.lean` and
`ComplexEntropyTheory.lean`.

Applications to physical time, causality, quantum measurement, or consciousness
are **[Interpretation]** or **[Conjecture]**, not consequences of the Lean
theorems. `papers/complex-entropy.md` labels those sections individually.

## 6. Source map

- `EntropyDefs.lean`, `EntropyTheory.lean`: definitions and conservation.
- `RealEntropy.lean`: real measure, bit prefixes, and refinement.
- `BitMeasure.lean`: digit measures and the vacuity theorem.
- `AtomicEntropy.lean`: positive-PMF framework.
- `PlateauDichotomy.lean`: plateau characterization and corrected bounds.
- `ComplexEntropyDefs.lean`, `ComplexEntropyTheory.lean`: complex representations.
