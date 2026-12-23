/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Large 4 (mistral-large-4-0), Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.TopBitsNumStructure

/-!
# Computational Verification of TopBitsNum Patterns

This file contains Lean-checked verifications of patterns observed in the
`topBitsNum` sequence, which encodes the leading binary digits of e−2.

## Verified patterns

1. **Invariance under odd steps**: For even N, `topBitsNum N = topBitsNum (N+1)`.
   This is PROVED in general (`TopBitsNumStructure.topBitsNum_invariant_of_even`).
   Here we verify it computationally for N ∈ [2, 100] as a sanity check.

2. **Popcount lower bound**: For N in [10, 100], the popcount ratio
   `popcount(topBitsNum N) / v₂(N!)` is at least 9/20 = 0.45.

All verifications are Lean-checked via `native_decide`.
-/

-- Line length linter disabled for computational verification code
set_option linter.style.longLine false

-- `native_decide` is used for Lean-checked computational verification
-- of concrete finite computations. This is intentional and safe here.
set_option linter.style.native false

set_option linter.style.emptyLine false

namespace TopBitsNumVerification

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open TopBitsNumStructure

/-! ## 1. TopBitsNum invariance under odd steps -/

set_option maxHeartbeats 16000000 in
-- Increased heartbeat limit for computationally intensive proofs
/-- Computational sanity check of the general invariance theorem
    (`TopBitsNumStructure.topBitsNum_invariant_of_even`) for N ∈ [2, 100]. -/
theorem topBitsNum_invariant_verified : ∀ N ∈ (Finset.Icc 2 100).filter (fun N => N % 2 = 0),
    topBitsNum N = topBitsNum (N + 1) := by
  native_decide

/-- Connect the computational verification to the general theorem. -/
theorem topBitsNum_invariant_verified_via_general {N : ℕ} (hN : 2 ≤ N) (hEven : N % 2 = 0) :
    topBitsNum N = topBitsNum (N + 1) :=
  topBitsNum_invariant_of_even hN hEven

/-! ## 2. Popcount lower bound -/

/-- Helper: popcount of a natural number (sum of binary digits). -/
def popcount (n : ℕ) : ℕ := (Nat.digits 2 n).sum

set_option maxHeartbeats 16000000 in
-- Increased heartbeat limit for computationally intensive proofs
/-- **Finite Lean verification:** For all N in [10, 100], the popcount of
    `topBitsNum N` is at least `(9/20) * v₂(N!)`. This gives a 1-bit density
    lower bound of 0.45 for e−2 only in the verified range. -/
theorem popcount_lower_bound_verified : ∀ N ∈ Finset.Icc 10 100,
    9 * padicValNat 2 (Nat.factorial N) ≤ 20 * popcount (topBitsNum N) := by
  native_decide

/-- **Verified consequence:** For N in [10, 100], the first `v₂(N!)` bits of e−2
    contain at least `(9/20)·v₂(N!)` ones. -/
theorem countUpTo_eNatSet_density_verified {N : ℕ} (hN : N ∈ Finset.Icc 10 100) :
    (9/20 : ℝ) * (padicValNat 2 (Nat.factorial N) : ℝ)
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
  have hN2 : 2 ≤ N := by
    rw [Finset.mem_Icc] at hN
    omega
  have h_bound := popcount_lower_bound_verified N hN
  -- Convert the popcount bound to a countUpTo bound using existing lemmas
  have h_modBitSum_eq : modBitSum N (padicValNat 2 (Nat.factorial N))
      = popcount (topBitsNum N) := by
    rw [modBitSum_eq_digits_sum N hN2]
    rfl
  have h_count_eq : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
      = (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    have h1 := countUpTo_eNatSet_eq_partialSum_bitSum hN2
    have h2 := partialSum_bitSum_eq_modBitSum hN2 (padicValNat 2 (Nat.factorial N))
    exact_mod_cast (h1.trans h2)
  rw [h_count_eq, h_modBitSum_eq]
  -- Now: (9/20) * v ≤ popcount(topBitsNum N)
  -- From h_bound: 9*v ≤ 20*popcount, so (9/20)*v ≤ popcount
  have h_bound' : (9 : ℝ) * (padicValNat 2 (Nat.factorial N) : ℝ)
      ≤ 20 * (popcount (topBitsNum N) : ℝ) := by exact_mod_cast h_bound
  linarith

/-! ## 3. Specific verified instances -/

/-- **Finite Lean verification:** `popcount(topBitsNum 40) = 18`, giving the
    ratio 18/38 ≈ 0.4737 at this single input. -/
theorem popcount_topBitsNum_40_eq_18 : popcount (topBitsNum 40) = 18 := by
  native_decide

/-- **Verified:** `popcount(topBitsNum 50) = 24`, giving ratio 24/47 ≈ 0.5106. -/
theorem popcount_topBitsNum_50_eq_24 : popcount (topBitsNum 50) = 24 := by
  native_decide

/-- **Verified:** `popcount(topBitsNum 60) = 28`, giving ratio 28/56 = 0.5000. -/
theorem popcount_topBitsNum_60_eq_28 : popcount (topBitsNum 60) = 28 := by
  native_decide

/-- **Verified:** `popcount(topBitsNum 70) = 34`, giving ratio 34/67 ≈ 0.5075. -/
theorem popcount_topBitsNum_70_eq_34 : popcount (topBitsNum 70) = 34 := by
  native_decide

/-! ## 4. Popcount at odd→even transitions

The invariance lemma shows popcount is preserved at even→odd steps.
The popcount only changes at odd→even steps. Here we verify the popcount
values at consecutive integers to observe the transition pattern. -/

/-- **Verified:** popcount(topBitsNum 39) = 17 and popcount(topBitsNum 40) = 18.
    Odd→even transition where popcount increased by 1. -/
theorem popcount_transition_39_40 : popcount (topBitsNum 39) = 17 ∧ popcount (topBitsNum 40) = 18 := by
  native_decide

/-- **Verified:** popcount(topBitsNum 49) = 24 and popcount(topBitsNum 50) = 24.
    Odd→even transition where popcount stayed the same. -/
theorem popcount_transition_49_50 : popcount (topBitsNum 49) = 24 ∧ popcount (topBitsNum 50) = 24 := by
  native_decide

end TopBitsNumVerification
