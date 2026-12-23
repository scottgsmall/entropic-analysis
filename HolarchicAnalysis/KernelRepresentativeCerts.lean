/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.KernelSpectrum

/-!
# Kernel-checked representative prime-spectrum certificates

This file provides **representative** kernel-verified certificates for prime
membership in the prime spectra of `e−2` and `π−3`.  Unlike the generated
certificates in `KernelSpectrumCerts.lean` (which use `native_decide` for
large bignum arithmetic), every side condition here is discharged by
`decide +kernel` or `norm_num` — so the Lean **kernel** re-checks each
computation from first principles, with **no** `_native.native_decide` axioms.

## Evidence label

- **Kernel-checked**: every arithmetic side condition is proved by
  `decide +kernel` (kernel-level `decide`) or `norm_num` (norm_num produces
  kernel-checked proof terms).  `#print axioms` on each theorem shows only
  `[propext, Classical.choice, Quot.sound]` — the standard logical axioms —
  with no `native_decide` axioms.

## Representatives proved

| Constant | Prime | Bit position `m` | Series order `n` (e−2 only) | Floor `K` | Floor `K'` |
|----------|-------|------------------|------------------------------|-----------|------------|
| `e−2`    | 2     | 4                | 4                            | 11        | 5          |
| `e−2`    | 3     | 3                | 4                            | 5         | 2          |
| `e−2`    | 5     | 10               | 6                            | 735       | 367        |
| `π−3`    | 2     | 6                | —                            | 9         | 4          |
| `π−3`    | 3     | 3                | —                            | 1         | 0          |
| `π−3`    | 5     | 15               | —                            | 4639      | 2319       |

For each prime we also prove the corresponding **natSet membership**
(layer-1 certificate): the bit position `m` itself lies in `natSetOfReal`.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false

open RealEntropy KernelSpectrum

namespace KernelRepresentativeCerts

/-! ## 1. Certificates for `e−2` (factorial series approximants) -/

/-- **Kernel-checked**: prime 2 divides the 1-bit position 4 of `e−2`
(series order n=4, floors K=11, K'=5).  All side conditions are small
enough for `decide +kernel`. -/
theorem cert_eMinusTwo_prime2 : 2 ∈ primeSpectrumOfReal (Real.exp 1 - 2) :=
  prime_mem_spectrum_eMinusTwo 2 4 4 11 5
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: prime 3 divides the 1-bit position 3 of `e−2`
(series order n=4, floors K=5, K'=2). -/
theorem cert_eMinusTwo_prime3 : 3 ∈ primeSpectrumOfReal (Real.exp 1 - 2) :=
  prime_mem_spectrum_eMinusTwo 3 3 4 5 2
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: prime 5 divides the 1-bit position 10 of `e−2`
(series order n=6, floors K=735, K'=367). -/
theorem cert_eMinusTwo_prime5 : 5 ∈ primeSpectrumOfReal (Real.exp 1 - 2) :=
  prime_mem_spectrum_eMinusTwo 5 10 6 735 367
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Layer-1 natSet memberships for `e−2` -/

/-- **Kernel-checked**: position 3 is a 1-bit position of `e−2` (prime 3 witness). -/
theorem natSet_mem_eMinusTwo_3 : 3 ∈ natSetOfReal (Real.exp 1 - 2) :=
  mem_natSet_eMinusTwo_of_cert 3 4 5 2
    (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: position 4 is a 1-bit position of `e−2` (prime 2 witness). -/
theorem natSet_mem_eMinusTwo_4 : 4 ∈ natSetOfReal (Real.exp 1 - 2) :=
  mem_natSet_eMinusTwo_of_cert 4 4 11 5
    (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: position 10 is a 1-bit position of `e−2` (prime 5 witness). -/
theorem natSet_mem_eMinusTwo_10 : 10 ∈ natSetOfReal (Real.exp 1 - 2) :=
  mem_natSet_eMinusTwo_of_cert 10 6 735 367
    (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 2. Certificates for `π−3` (mathlib 20-digit π bounds) -/

/-- **Kernel-checked**: prime 2 divides the 1-bit position 6 of `π−3`
(floors K=9, K'=4). -/
theorem cert_piMinusThree_prime2 : 2 ∈ primeSpectrumOfReal (Real.pi - 3) :=
  prime_mem_spectrum_piMinusThree 2 6 9 4
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: prime 3 divides the 1-bit position 3 of `π−3`
(floors K=1, K'=0). -/
theorem cert_piMinusThree_prime3 : 3 ∈ primeSpectrumOfReal (Real.pi - 3) :=
  prime_mem_spectrum_piMinusThree 3 3 1 0
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: prime 5 divides the 1-bit position 15 of `π−3`
(floors K=4639, K'=2319). -/
theorem cert_piMinusThree_prime5 : 5 ∈ primeSpectrumOfReal (Real.pi - 3) :=
  prime_mem_spectrum_piMinusThree 5 15 4639 2319
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Layer-1 natSet memberships for `π−3` -/

/-- **Kernel-checked**: position 3 is a 1-bit position of `π−3` (prime 3 witness). -/
theorem natSet_mem_piMinusThree_3 : 3 ∈ natSetOfReal (Real.pi - 3) :=
  mem_natSet_piMinusThree_of_cert 3 1 0
    (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: position 6 is a 1-bit position of `π−3` (prime 2 witness). -/
theorem natSet_mem_piMinusThree_6 : 6 ∈ natSetOfReal (Real.pi - 3) :=
  mem_natSet_piMinusThree_of_cert 6 9 4
    (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Kernel-checked**: position 15 is a 1-bit position of `π−3` (prime 5 witness). -/
theorem natSet_mem_piMinusThree_15 : 15 ∈ natSetOfReal (Real.pi - 3) :=
  mem_natSet_piMinusThree_of_cert 15 4639 2319
    (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end KernelRepresentativeCerts
