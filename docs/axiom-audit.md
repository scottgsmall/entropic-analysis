# Axiom and Proof-Dependency Audit

Run:

```bash
lake env lean scripts/Audit.lean
```

## Standard logical dependencies

The audited headline theorems for entropy conservation, refinement, atomic
measures, vacuity, plateau dichotomy, smooth-set reduction, reciprocal sums,
run theorems, witness counts, witness zeta, the coprime-sum lemma, AI mutual
information, and Liouville-constant infinitude report only:

```text
propext, Classical.choice, Quot.sound
```

These are standard Lean logical axioms. The two explicit open axioms below are
**not** dependencies of those audited theorems.

## Explicit open axioms

`HolarchicNatSetTheory.lean` also declares:

- `piNatSet_superpolynomial`;
- `factorial_partial_sum_linear_ones`.

Both remain **[Open]**. Theorems that use them are conditional and must not be
cited as unconditional proofs. In particular, `piNatSetPrimeDivisorsInfinite`
depends on `piNatSet_superpolynomial`.

The audit also confirms that `piNatSetPrimeDivisorsInfinite` depends on
`piNatSet_superpolynomial`, while `eNatSet_superpolynomial_of_factorial` and
`eNatSetPrimeDivisorsInfinite` depend on `factorial_partial_sum_linear_ones`.

The publication gate is therefore not “no axioms”; it is that every axiom and
dependency is disclosed.

## `native_decide` certificates

The following modules contain `native_decide` (source scan complete for this
release): `KernelSpectrum`, `KernelSpectrumCerts`, `PrimeMultiplesCommon`,
`PrimeMultiplesVerification`, `PrimeMultiplesExtended`, `PrimeMultiplesBatch2`
through `PrimeMultiplesBatch9`, `PrimeSpectrumGenerated`, `TopBitsNumStructure`,
and `TopBitsNumVerification`.

`#print axioms` reports generated `_native.native_decide` axioms in addition to
the standard logical axioms. These are **Lean-checked certificates with
native-decide trust assumptions**, not pure kernel-reduction proofs. The audit
script includes representative capstones from each additional family and the
`pmh_all_verified` theorem from every `PrimeMultiples*` data module, so their
generated native dependencies are printed rather than hidden behind a
hypothesis-accepting wrapper.

The audited certificate capstones do **not** depend on either explicit open
axiom above. Their finite statements must still not be interpreted as proofs of
infinitude. The audit separately confirms that `eNatSetPrimeDivisorsInfinite`
does depend on `factorial_partial_sum_linear_ones`.

## Why this distinction matters

“Proved in Lean” can include different trust assumptions. This repository uses
**Lean-checked** as the broad term and discloses `native_decide` and open-axiom
dependencies separately. Readers can reproduce the audit rather than relying on
informal claims about Lean verification.
