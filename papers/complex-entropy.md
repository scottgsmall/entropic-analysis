# Complex Entropy: Formal Representations and Interpretive Limits

**Scott G. Small**  
Curated public overview prepared with **Mistral Vibe**, Mistral AI. Original
module-level author headers are preserved.

## 1. Polar representation

For total entropy `H` and intropy `I_in`, define the phase

```text
θ = (π / 2) · I_in / H
```

with `θ = 0` when `H = 0`, and represent complex entropy by

```text
z = H · exp(iθ).
```

The magnitude is `|z| = H`; changing the observable changes the
intropy/extropy split and hence the phase. **[Formal]** Definitions and norm
lemmas are in `ComplexEntropyDefs.lean` and `ComplexEntropyTheory.lean`.
`norm_complexEntropy` assumes a finite, nonzero measure (`μ ≠ 0`). The phase
bounds additionally assume nonnegative intropy and, for the upper bound, a
nonzero σ-class measure; see `entropyPhase_nonneg` and
`entropyPhase_le_pi_div_two`.

## 2. Rectangular representation is distinct

A second encoding is:

```text
z_rect = I_ex + i · I_in.
```

Under `μ ≠ 0`, a nonzero functional-fiber measure, and a nonzero σ-class
measure, `rectangularEntropy_re_add_im` proves
`Re(z_rect) + Im(z_rect) = H`. The rectangular representation generally has
different modulus and phase from the polar representation, so the two encodings
must not be identified pointwise. **[Formal, with the stated hypotheses]**

## 3. Arithmetic is not automatically physics

The modules prove algebraic properties of these representations, including
circle norms and selected addition/multiplication formulas, with the hypotheses
stated on each lemma. **[Formal]**

Interpretations involving physical time, causality, quantum measurement,
consciousness, or scalar potentials are **[Interpretation]** or
**[Conjecture]** unless separately proved. No such physical application follows
merely from the complex arithmetic.

## 4. Landauer caveat

Landauer's principle concerns heat dissipated by **erasing** a bit, with lower
bound `k_B T ln 2`. **[Known]** It does not assign that bound automatically to
every memory read or write. Any physical computing-cost model needs additional
hardware-specific assumptions.

## 5. Source map

- `ComplexEntropyDefs.lean`: polar/rectangular definitions and basic geometry.
- `ComplexEntropyTheory.lean`: proved algebraic properties.
- `EntropyDefs.lean`, `EntropyTheory.lean`: underlying entropy conservation.
- `STATUS.md`: evidence labels and current limits.
