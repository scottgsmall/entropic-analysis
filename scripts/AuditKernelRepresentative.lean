/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.KernelRepresentativeCerts

/-!
# Audit: kernel-checked representative prime-spectrum certificates

This file `#print axioms` for every capstone theorem in
`HolarchicAnalysis/KernelRepresentativeCerts.lean`.

**Expected result**: each theorem depends only on the standard logical axioms
`[propext, Classical.choice, Quot.sound]` — with **no** `_native.native_decide`
axioms and **no** `sorry`/`admit`.

Run with: `lake env lean scripts/AuditKernelRepresentative.lean`
-/

open KernelRepresentativeCerts

/-! ## `e−2` prime-spectrum capstones -/

#print axioms cert_eMinusTwo_prime2
#print axioms cert_eMinusTwo_prime3
#print axioms cert_eMinusTwo_prime5

/-! ## `e−2` natSet membership capstones -/

#print axioms natSet_mem_eMinusTwo_3
#print axioms natSet_mem_eMinusTwo_4
#print axioms natSet_mem_eMinusTwo_10

/-! ## `π−3` prime-spectrum capstones -/

#print axioms cert_piMinusThree_prime2
#print axioms cert_piMinusThree_prime3
#print axioms cert_piMinusThree_prime5

/-! ## `π−3` natSet membership capstones -/

#print axioms natSet_mem_piMinusThree_3
#print axioms natSet_mem_piMinusThree_6
#print axioms natSet_mem_piMinusThree_15
