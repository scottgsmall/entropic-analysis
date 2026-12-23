/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Large 4 (mistral-large-4-0), Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory

/-!
# Structural Lemmas for TopBitsNum

Proves `topBitsNum_invariant_of_even`: when N is even, `topBitsNum N = topBitsNum (N+1)`.
For odd→even and even→even transitions, this module records informal proof
strategies and proves finite-range theorems (`odd_to_even_formula_verified` and
`even_to_even_formula_verified`). The general transition formulas remain open.
-/

-- `native_decide` is used for Lean-checked computational verification
-- of concrete finite computations. This is intentional and safe here.
set_option linter.style.native false

set_option linter.style.emptyLine false

namespace TopBitsNumStructure

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory

/-! ## 1. Private helpers for the invariance proof

    **Convention:** Declarations marked `private` are implementation details.
    They may be renamed, refactored, or removed without updating documentation.
    Only the `public` theorems referenced in public documentation form the stable API. -/

/-- When N+1 is odd, the 2-adic valuation of (N+1)! equals that of N!.
    This is because the extra factor (N+1) contributes no factors of 2. -/
private lemma padicValNat_factorial_succ_of_odd {N : ℕ} (hOdd : (N + 1) % 2 = 1) :
    padicValNat 2 (Nat.factorial (N + 1)) = padicValNat 2 (Nat.factorial N) := by
  rw [Nat.factorial_succ]
  have hcp : padicValNat 2 (N + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd h
    rw [hOdd] at hmod
    omega
  rw [padicValNat.mul (by omega : N + 1 ≠ 0) (Nat.factorial_ne_zero N), hcp, zero_add]

/-- Commutativity identity: `(a / m) * (d * m) = d * (m * (a / m))`.
    Pure associativity/commutativity of multiplication. -/
private lemma mul_div_swap (a m d : ℕ) : (a / m) * (d * m) = d * (m * (a / m)) := by
  calc
    (a / m) * (d * m) = ((a / m) * d) * m := by rw [mul_assoc]
    _ = (d * (a / m)) * m := by rw [mul_comm (a / m) d]
    _ = d * ((a / m) * m) := by rw [mul_assoc]
    _ = d * (m * (a / m)) := by rw [mul_comm (a / m) m]

/-- Key inequality: if `r < m` and `1 < d`, then `d * r + 1 < d * m`.
    Because `r + 1 ≤ m` and `1 < d` implies `d*r + 1 < d*r + d = d*(r+1) ≤ d*m`. -/
private lemma mul_add_one_lt_mul_of_lt {r m d : ℕ} (hr : r < m) (hd : 1 < d) :
    d * r + 1 < d * m := by
  have h_le : r + 1 ≤ m := by omega
  have h_lt : d * r + 1 < d * r + d := by omega
  have h_eq : d * r + d = d * (r + 1) := by ring
  have h_le2 : d * (r + 1) ≤ d * m := Nat.mul_le_mul_left d h_le
  rw [h_eq] at h_lt
  exact lt_of_lt_of_le h_lt h_le2

/-! ## 2. Invariance under odd steps (even N) -/

/-- When N is even, N+1 is odd, so v₂((N+1)!) = v₂(N!) and the odd part of (N+1)!
    is (N+1) times the odd part of N!. The recurrence A(N+1) = (N+1)·A(N) + 1
    then preserves the integer quotient because the extra +1 is absorbed by the
    denominator scaling.

    **Proof outline:**
    1. v₂((N+1)!) = v₂(N!) since N+1 is odd (`padicValNat_factorial_succ_of_odd`)
    2. The denominator scales by (N+1): `(N+1)!/2^v = (N+1) * (N!/2^v)`
    3. Apply `Nat.div_eq_of_lt_le` with key inequality `mul_add_one_lt_mul_of_lt`
    4. The commutativity identity `mul_div_swap` handles the algebra -/
theorem topBitsNum_invariant_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : N % 2 = 0) :
    topBitsNum N = topBitsNum (N + 1) := by
  have hOdd : (N + 1) % 2 = 1 := by
    have := Nat.mod_add_div N 2
    omega
  -- Step 1: v₂((N+1)!) = v₂(N!)
  have hv_eq := padicValNat_factorial_succ_of_odd hOdd
  unfold topBitsNum
  rw [hv_eq]
  rw [factorialPartialSumNum_succ N hN]
  -- Step 2: denominator scaling
  set v := padicValNat 2 (Nat.factorial N) with hv
  have h_div : 2^v ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1)
      (Nat.factorial_ne_zero N)).mpr (le_refl _)
  have h_denom_succ : Nat.factorial (N + 1) / 2^v
      = (N + 1) * (Nat.factorial N / 2^v) := by
    rw [Nat.factorial_succ, Nat.mul_div_assoc (N + 1) h_div]
  rw [h_denom_succ]
  set m := Nat.factorial N / 2^v with hm
  set A := factorialPartialSumNum N with hA
  have hm_pos : 0 < m := by
    rw [hm]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) h_div) (by positivity)
  -- Step 3: apply Nat.div_eq_of_lt_le
  refine (Nat.div_eq_of_lt_le (k := A / m) (n := (N + 1) * m)
    (m := (N + 1) * A + 1) ?_ ?_).symm
  · -- lo: (A/m) * ((N+1)*m) ≤ (N+1)*A + 1
    rw [mul_div_swap A m (N + 1)]
    have h_mul_div_le : m * (A / m) ≤ A := Nat.mul_div_le A m
    have h_le : (N + 1) * (m * (A / m)) ≤ (N + 1) * A :=
      Nat.mul_le_mul_left (N + 1) h_mul_div_le
    omega
  · -- hi: (N+1)*A + 1 < (A/m + 1) * ((N+1)*m)
    have h_divmod := Nat.div_add_mod A m
    have hr_lt_m : A % m < m := Nat.mod_lt _ hm_pos
    have hN1 : 1 < N + 1 := by omega
    -- Expand LHS using the division algorithm
    have hLHS : (N + 1) * A + 1 = (N + 1) * (m * (A / m)) + ((N + 1) * (A % m) + 1) := by
      calc
        (N + 1) * A + 1 = (N + 1) * (m * (A / m) + A % m) + 1 := by
          conv => lhs; arg 1; rw [h_divmod.symm]
        _ = ((N + 1) * (m * (A / m)) + (N + 1) * (A % m)) + 1 := by rw [mul_add]
        _ = (N + 1) * (m * (A / m)) + ((N + 1) * (A % m) + 1) := by omega
    -- Expand RHS
    have hRHS : (A / m + 1) * ((N + 1) * m) = (N + 1) * (m * (A / m)) + (N + 1) * m := by
      rw [add_mul, one_mul, mul_div_swap A m (N + 1)]
    rw [hLHS, hRHS]
    -- Cancel the common term, apply the key inequality
    have h_key : (N + 1) * (A % m) + 1 < (N + 1) * m :=
      mul_add_one_lt_mul_of_lt hr_lt_m hN1
    omega

/-- The tail error e−2 − A_N/N! is bounded by 2/(N+1)!. -/
theorem tail_error_bound (N : ℕ) (hN : 2 ≤ N) :
    Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ)
      < 2 / (Nat.factorial (N + 1) : ℝ) := by
  have htail := factorial_tail_pos_lt N hN
  linarith [htail]

/-- The tail error is positive: e−2 > A_N/N!. -/
theorem tail_error_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ) := by
  have htail := factorial_tail_pos_lt N hN
  linarith [htail]

/-! ## 3. Odd→even transition formula

The general odd→even formula is **not** proved as a general theorem in this
module. The following is an informal proof strategy; the Lean theorem below
verifies only the explicit finite range odd `N ∈ [3, 49]`.

**Informal proof strategy:** For odd N, let k = v₂(N+1). Write N+1 = 2^k·t.
Let v = v₂(N!), m = N!/2^v, A = A_N, q = A/m, r = A%m.
Let D = (N+1)·m/2^k = t·m (exact division since 2^k ∣ N+1).

Then:
- v₂((N+1)!) = v + k
- odd part of (N+1)! = D = t·m
- A_{N+1} = (N+1)·A + 1 = 2^k·t·(q·m + r) + 1 = q·2^k·D + (2^k·t·r + 1)

topBitsNum(N+1) = A_{N+1}/D = q·2^k + (2^k·t·r + 1)/D

Let δ = (2^k·t·r + 1)/D. Since r < m:
2^k·t·r + 1 < 2^k·t·r + 2^k·t = 2^k·t·(r+1) ≤ 2^k·t·m = 2^k·D
giving δ < 2^k. This outline is not a completed Lean proof.
-/

/-- Helper: popcount of a natural number. -/
def popcount (n : ℕ) : ℕ := (Nat.digits 2 n).sum

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for computationally intensive proofs
/-- **Finite Lean verification:** For all odd N in [3, 49], the natural-number
    subtraction `topBitsNum(N+1) - 2^k·topBitsNum(N)` is below `2^k`, where
    `k = v₂(N+1)` (natural subtraction is truncated). Popcount is non-decreasing. -/
theorem odd_to_even_formula_verified : ∀ N ∈ (Finset.Icc 3 49).filter (fun N => N % 2 = 1),
    (topBitsNum (N + 1) - 2^(padicValNat 2 (N + 1)) * topBitsNum N) < 2^(padicValNat 2 (N + 1)) ∧
    popcount (topBitsNum N) ≤ popcount (topBitsNum (N + 1)) := by
  native_decide

/-! ## 3b. Even→even composition formula

For even N, going two steps to N+2 (also even), the proposed formula is
`topBitsNum(N+2) = 2^k·topBitsNum(N) + δ` where `k = v₂(N+2)` and `0 ≤ δ < 2^k`.
This is an informal strategy, not a general Lean theorem; the theorem below
verifies only even `N ∈ [2, 48]`.

**Informal proof strategy:** Let v = v₂(N!), m = N!/2^v, A = A_N, q = A/m, r = A%m.
Let k = v₂(N+2). Then:
- v₂((N+2)!) = v + k (since N+1 is odd, v₂(N+1)=0)
- m_{N+2} = (N+2)(N+1)m/2^k =: D
- A_{N+2} = (N+2)(N+1)A + (N+3) = q·2^k·D + ((N+2)(N+1)r + (N+3))

topBitsNum(N+2) = q·2^k + ((N+2)(N+1)r + (N+3))/D

Let δ = ((N+2)(N+1)r + (N+3))/D. Since r < m and N ≥ 2:
(N+2)(N+1)r + (N+3) ≤ (N+2)(N+1)(m-1) + (N+3)
= (N+2)(N+1)m - (N+2)(N+1) + (N+3) < (N+2)(N+1)m = 2^k·D
giving δ < 2^k. This outline is not a completed Lean proof.
-/

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for computationally intensive proofs
/-- **Finite Lean verification:** For all even N in [2, 48], the natural-number
    subtraction `topBitsNum(N+2) - 2^k·topBitsNum(N)` is below `2^k`, where
    `k = v₂(N+2)` (natural subtraction is truncated). Popcount is non-decreasing. -/
theorem even_to_even_formula_verified : ∀ N ∈ (Finset.Icc 2 48).filter (fun N => N % 2 = 0),
    (topBitsNum (N + 2) - 2^(padicValNat 2 (N + 2)) * topBitsNum N) < 2^(padicValNat 2 (N + 2)) ∧
    popcount (topBitsNum N) ≤ popcount (topBitsNum (N + 2)) := by
  native_decide

/-! ## 4. Conjectural δ interpretation (open)

The following proposed equivalence is **not** proved or computationally
verified in this public module:

**δ = 0 at odd→even transition N→N+1 if and only if the next k = v₂(N+1)
binary digits of e−2 (after position v₂(N!)) are all 0.**

The related proposal that `popcount(δ)` counts the 1s among those k bits is
likewise conjectural. If established, these statements would connect popcount
growth to the binary expansion of e−2; they are not formal results here.
-/

end TopBitsNumStructure
