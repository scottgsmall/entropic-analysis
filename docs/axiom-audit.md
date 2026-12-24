# Axiom and Proof-Dependency Audit

Run the complementary audits:

```bash
python3 scripts/check_open_axiom_split.py
lake env lean scripts/Audit.lean
lake env lean scripts/AuditOpenProblems.lean
lake env lean scripts/AuditKernelRepresentative.lean
lake env lean scripts/AuditDistributedAssignment.lean
```

## Default root and explicit open problems

The default `HolarchicAnalysis` root does **not** import
`HolarchicAnalysis/OpenProblems.lean` and contains no `axiom` declarations.
The static check above enforces that boundary.

The opt-in `HolarchicAnalysis/OpenProblems.lean` module contains exactly two
open assumptions:

- `piNatSet_superpolynomial`;
- `factorial_partial_sum_linear_ones`.

Both remain **[Open]**. Conditional reductions remain in the unconditional
theory module and report only standard logical axioms. The opt-in audit
confirms:

- `piNatSetPrimeDivisorsInfinite` depends on `piNatSet_superpolynomial`;
- `eNatSet_superpolynomial_of_factorial` and `eNatSetPrimeDivisorsInfinite`
  depend on `factorial_partial_sum_linear_ones`.

These capstones must not be cited as unconditional proofs.

## Standard logical dependencies

The audited headline theorems for entropy conservation, refinement, atomic
measures, vacuity, plateau dichotomy, smooth-set reduction, reciprocal sums,
run theorems, witness counts, witness zeta, the coprime-sum lemma, AI expected
utility, finite MI nonnegativity, symmetry, general deterministic
post-processing, distributed-assignment information and cost algebra, exact
two-task examples, and Liouville-constant infinitude report only:

```text
propext, Classical.choice, Quot.sound
```

The general deterministic DPI is `I(target; g ∘ prediction) ≤
I(target; prediction)` for arbitrary finite observables. Stochastic Markov
kernels are not claimed.

## Distributed-assignment audit

`scripts/AuditDistributedAssignment.lean` prints dependencies for all 42 named
lemmas in the two new modules. Every report contains only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`, generated `native_decide`
axiom, or opt-in open assumption. The formal results concern deterministic
decoders and normalized cost algebra. The scheduler simulator is computational
evidence, and `papers/measure-space-design.md` contains mathematical proofs that
have not been formalized in Lean.

## Kernel-checked representative certificates

`KernelRepresentativeCerts.lean` contains 12 small e−2 and π−3 membership and
natSet representatives. Their arithmetic side conditions use `decide +kernel`
or `norm_num`. Every theorem in `AuditKernelRepresentative.lean` reports only
the three standard logical axioms above, with no generated native axioms and
no `sorryAx`.

## `native_decide` certificates

Modules with `native_decide` proof tactics (not merely documentation mentions)
are `KernelSpectrumCerts`, `PrimeMultiplesCommon`,
`PrimeMultiplesVerification`, `PrimeMultiplesExtended`,
`PrimeMultiplesBatch2` through `PrimeMultiplesBatch9`,
`PrimeSpectrumGenerated`, `TopBitsNumStructure`, and
`TopBitsNumVerification`.

`#print axioms` reports generated `_native.native_decide` axioms in addition
to the standard logical axioms. These are **Lean-checked certificates with
native-decide trust assumptions**, not pure kernel-reduction proofs. The main
audit includes representative capstones and every `PrimeMultiples*`
`pmh_all_verified` theorem so the generated dependencies are visible.

The audited finite certificate capstones do not depend on either open
assumption. They must not be interpreted as proofs of infinitude.

## Why the distinction matters

“Proved in Lean” can include different trust assumptions. This repository
uses **Lean-checked** as the broad term, **kernel-checked** only for proofs
whose computations are re-checked by the Lean kernel, and discloses
`native_decide` and open-assumption dependencies separately. Readers can
reproduce every audit rather than relying on informal verification claims.
