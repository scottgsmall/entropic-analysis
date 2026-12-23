/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicSetLikeDefs


/-! Definitions and Theory of Holarchic Sets of Nats -/

set_option linter.style.longLine false

namespace HolarchicNatSet

open HolarchicSetLike.Defs

namespace Defs

/-! ## Specific nat sets of interest -/

def two_omega : Set (Set Nat) := {S : Set Nat | S.Infinite}

def two_less_than_omega : Set (Set Nat) := {S : Set Nat | S.Finite}

def set_of_all_nat_singletons : Set (Set Nat) := { s : Set Nat | ∃ n : Nat, s = {n} }


/-! ## Binary decoding: infinite subsets of ℕ → ℝ -/

/-- The weight carried by position `n` in the binary encoding. -/
noncomputable def w (n : ℕ) : ℝ := (2 : ℝ) ⁻¹ ^ n

open Classical in
/-- Map any subset of ℕ to ℝ via the binary expansion ∑' n, w n * [n ∈ s]. -/
noncomputable def rS : Set ℕ → ℝ := fun s => ∑' n : ℕ, if n ∈ s then w n else 0

/-- Map infinite subsets of ℕ to ℝ. -/
noncomputable def infiniteNatSetToReal : two_omega → ℝ := fun s => rS (s : Set ℕ)


/-! ## Prime divisors of infinite subsets of ℕ -/

def primeDivisors (S : Set ℕ) : Set ℕ := {p | Nat.Prime p ∧ ∃ n, n ∈ S ∧ p ∣ n}


/-! ## Recursive prime factors (including prime factors of exponents) -/

/-- Termination measure: for `n ≥ 2` and prime `p`, the exponent of `p` in the
factorization of `n` is strictly smaller than `n` (since `p ^ v ≤ n` and
`v < 2 ^ v ≤ p ^ v`). -/
lemma factorization_lt {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    n.factorization p < n := by
  have hn0 : n ≠ 0 := by omega
  have hpow : p ^ (n.factorization p) ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hle : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hpow
  have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
  have hle2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left (Nat.Prime.two_le hp) _
  omega

/-- For `n ≥ 2` every factorization exponent is strictly smaller than `n`
(`factorization_lt` for prime indices; `0` for composite indices). -/
lemma factorization_lt' {p n : ℕ} (hn : 2 ≤ n) : n.factorization p < n := by
  by_cases hp : Nat.Prime p
  · exact factorization_lt hp hn
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega

/-- The recursive prime factors of `n`: the primes dividing `n`, together with
the recursive prime factors of every exponent in the prime factorization of
`n`.  The recursion terminates by `factorization_lt'`: each recursive call is on
the exponent `n.factorization p < n`. -/
def recursivePrimeFactors : ℕ → Finset ℕ
  | n =>
    if _h : n < 2 then ∅
    else
      n.primeFactors ∪
        (n.primeFactors.biUnion fun p => recursivePrimeFactors (n.factorization p))
termination_by n => n
decreasing_by
  exact factorization_lt' (by omega)

lemma recursivePrimeFactors_of_lt_two {n : ℕ} (h : n < 2) :
    recursivePrimeFactors n = ∅ := by
  rw [recursivePrimeFactors.eq_1, dite_eq_left h]

lemma recursivePrimeFactors_eq {n : ℕ} (h : 2 ≤ n) :
    recursivePrimeFactors n =
      n.primeFactors ∪
        (n.primeFactors.biUnion fun p => recursivePrimeFactors (n.factorization p)) := by
  rw [recursivePrimeFactors.eq_1, dite_eq_right (by omega : ¬ n < 2)]

lemma primeFactors_subset_recursivePrimeFactors (n : ℕ) :
    n.primeFactors ⊆ recursivePrimeFactors n := by
  by_cases h : n < 2
  · have hpf : n.primeFactors = ∅ := by
      interval_cases n <;> simp
    rw [hpf, recursivePrimeFactors_of_lt_two h]
  · rw [recursivePrimeFactors_eq (by omega)]
    exact Finset.subset_union_left

lemma recursivePrimeFactors_prime {p : ℕ} (hp : Nat.Prime p) :
    recursivePrimeFactors p = {p} := by
  rw [recursivePrimeFactors_eq (Nat.Prime.two_le hp), hp.primeFactors]
  simp [hp.factorization_self, recursivePrimeFactors_of_lt_two (by norm_num : (1 : ℕ) < 2)]

lemma recursivePrimeFactors_pow {p k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) :
    recursivePrimeFactors (p ^ k) = {p} ∪ recursivePrimeFactors k := by
  have h2 : 2 ≤ p ^ k := by
    have hle : p ^ 1 ≤ p ^ k :=
      pow_le_pow_right₀ (Nat.Prime.one_lt hp).le (Nat.one_le_iff_ne_zero.mpr hk)
    rw [pow_one] at hle
    exact le_trans (Nat.Prime.two_le hp) hle
  rw [recursivePrimeFactors_eq h2, Nat.primeFactors_prime_pow hk hp]
  simp [hp.factorization_pow]

/-- Example of strictness: `8 = 2^3` has conventional prime factors `{2}` but
recursive prime factors `{2, 3}` (the exponent `3` contributes its own prime). -/
example : recursivePrimeFactors 8 = {2, 3} := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, recursivePrimeFactors_pow Nat.prime_two (by norm_num),
    recursivePrimeFactors_prime (by decide : Nat.Prime 3)]
  norm_num

/-- The recursive prime divisors of a nat set `S`: primes appearing anywhere in
the full recursive factorization of some member of `S`.  The clause `n = 0`
mirrors the convention of `primeDivisors` that every prime divides `0`. -/
def recursivePrimeDivisors (S : Set ℕ) : Set ℕ :=
  {p | Nat.Prime p ∧ ∃ n, n ∈ S ∧ (p ∈ recursivePrimeFactors n ∨ n = 0)}

lemma primeDivisors_subset_recursivePrimeDivisors (S : Set ℕ) :
    primeDivisors S ⊆ recursivePrimeDivisors S := by
  intro p hp
  obtain ⟨hp_prime, n, hnS, hpdvd⟩ := hp
  refine ⟨hp_prime, n, hnS, ?_⟩
  by_cases hn0 : n = 0
  · exact Or.inr hn0
  · exact Or.inl (primeFactors_subset_recursivePrimeFactors n
      (Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, hn0⟩))


/-! ## The base-2 Liouville constant -/

/-- The set {0!, 1!, 2!, ...} as a subset of ℕ. -/
noncomputable def baseTwoLiouvilleConstantNatSet : Set ℕ := Set.range (fun i : ℕ => Nat.factorial i)

private lemma baseTwoLiouvilleConstantNatSet_infinite :
    (baseTwoLiouvilleConstantNatSet : Set ℕ).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  refine ⟨Nat.factorial (n+1), ⟨n+1, rfl⟩, ?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.self_le_factorial (n+1))

/-- The base-2 Liouville constant L₂ = 1/2 + ∑' i, 2^{-(i+1)!}. -/
noncomputable def baseTwoLiouvilleConstant : ℝ :=
  (1/2 : ℝ) + infiniteNatSetToReal ⟨baseTwoLiouvilleConstantNatSet,
      baseTwoLiouvilleConstantNatSet_infinite⟩

def baseTwoLiouvilleConstantNatSetPrimeDivisors : Set ℕ :=
  primeDivisors (baseTwoLiouvilleConstantNatSet : Set ℕ)


/-! ## π - 3 (fractional part of π) -/

/-! Machin's formula and rational approximants -/

-- Floor of a rational, computed by integer division.
private def floorQ (q : ℚ) : ℤ := q.num / (q.den : ℤ)

private def machinTerm (a k : ℕ) : ℚ :=
  (-1 : ℚ)^k / ((2 * k + 1 : ℕ) : ℚ) / (a : ℚ)^(2 * k + 1)

-- The m-term rational approximation to π - 3 via Machin's formula.
private def q (m : ℕ) : ℚ :=
  16 * (∑ k ∈ Finset.range m, machinTerm 5 k) -
    4 * (∑ k ∈ Finset.range m, machinTerm 239 k) - 3

private def piBit (m n : ℕ) : ℤ :=
  floorQ (((2 : ℚ)^n) * q m) - 2 * floorQ (((2 : ℚ)^(n - 1)) * q m)

private lemma machin : Real.pi / 4 = 4 * Real.arctan (1/5 : ℝ) - Real.arctan (1/239 : ℝ) := by
  have e1 : ((1/5 : ℝ) + (1/5)) / (1 - (1/5 : ℝ) * (1/5)) = (5/12 : ℝ) := by norm_num
  have e2 : ((5/12 : ℝ) + (5/12)) / (1 - (5/12 : ℝ) * (5/12)) = (120/119 : ℝ) := by norm_num
  have e3 : ((120/119 : ℝ) + (-1 : ℝ)) / (1 - (120/119 : ℝ) * (-1 : ℝ)) = (1/239 : ℝ) := by norm_num
  have h1 : Real.arctan (1/5 : ℝ) + Real.arctan (1/5 : ℝ) = Real.arctan (5/12 : ℝ) := by
    rw [Real.arctan_add (by norm_num : (1/5 : ℝ) * (1/5 : ℝ) < 1), e1]
  have h2 : Real.arctan (5/12 : ℝ) + Real.arctan (5/12 : ℝ) = Real.arctan (120/119 : ℝ) := by
    rw [Real.arctan_add (by norm_num : (5/12 : ℝ) * (5/12 : ℝ) < 1), e2]
  have h3 : Real.arctan (120/119 : ℝ) + Real.arctan (-1 : ℝ) = Real.arctan (1/239 : ℝ) := by
    rw [Real.arctan_add (by norm_num : (120/119 : ℝ) * (-1 : ℝ) < 1), e3]
  rw [Real.arctan_neg, Real.arctan_one] at h3
  have h4 : 4 * Real.arctan (1/5 : ℝ) = Real.arctan (120/119 : ℝ) := by linarith [h1, h2]
  have h5 : Real.pi / 4 = Real.arctan (120/119 : ℝ) - Real.arctan (1/239 : ℝ) := by
    linear_combination -h3
  rw [← h4] at h5
  exact h5


/- Bounds on π -/

lemma pi_lt_four : Real.pi < 4 := by
  have h_arctan_lt : Real.arctan (1/5 : ℝ) < 1/5 :=
    Real.arctan_lt_self (by norm_num : 0 < (1/5 : ℝ))
  have h_arctan_pos : 0 < Real.arctan (1/239 : ℝ) :=
    Real.arctan_pos.mpr (by norm_num : 0 < (1/239 : ℝ))
  linarith [machin]

lemma three_lt_pi : 3 < Real.pi := by
  by_contra h
  push Not at h  -- h: Real.pi ≤ 3
  have h_div : Real.pi / 6 ≤ 1/2 := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htwo_le_pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx1 : -(Real.pi / 2) ≤ Real.pi / 6 := by
    have hpos : 0 ≤ Real.pi / 6 := by positivity
    linarith
  have hx2 : Real.pi / 6 ≤ Real.pi / 2 := by linarith
  have hy1 : -(Real.pi / 2) ≤ (1/2 : ℝ) := by linarith
  have hy2 : (1/2 : ℝ) ≤ Real.pi / 2 := by linarith
  have h_sin_le : Real.sin (Real.pi / 6) ≤ Real.sin (1/2) :=
    (Real.strictMonoOn_sin.le_iff_le ⟨hx1, hx2⟩ ⟨hy1, hy2⟩).mpr h_div
  rw [Real.sin_pi_div_six] at h_sin_le
  have h_sin_half_lt : Real.sin (1/2) < 1/2 := Real.sin_lt (by norm_num : 0 < (1/2 : ℝ))
  linarith


/- Properties of rational approximation to π - 3 via Machin's formula. -/

private lemma machinTerm_real (a k : ℕ) :
    (machinTerm a k : ℝ) = (-1 : ℝ)^k * (1/(a : ℝ))^(2*k+1) / (2*k+1 : ℕ) := by
  unfold machinTerm; push_cast; rw [one_div_pow, one_div]; ring

private lemma hasSum_machinTerm_5 :
    HasSum (fun k : ℕ => (machinTerm 5 k : ℝ)) (Real.arctan (1/5 : ℝ)) := by
  have h := Real.hasSum_arctan (x := (1:ℝ)/5) (by norm_num : ‖(1:ℝ)/5‖ < 1)
  have hEq : (fun k : ℕ => (machinTerm 5 k : ℝ))
      = fun n : ℕ => (-1 : ℝ)^n * ((1:ℝ)/5)^(2*n+1) / (2*n+1 : ℕ) := by
    funext k; simp only [machinTerm_real 5 k, push_cast]
  rw [hEq]; exact h

private lemma hasSum_machinTerm_239 :
    HasSum (fun k : ℕ => (machinTerm 239 k : ℝ)) (Real.arctan (1/239 : ℝ)) := by
  have h := Real.hasSum_arctan (x := (1:ℝ)/239) (by norm_num : ‖(1:ℝ)/239‖ < 1)
  have hEq : (fun k : ℕ => (machinTerm 239 k : ℝ))
      = fun n : ℕ => (-1 : ℝ)^n * ((1:ℝ)/239)^(2*n+1) / (2*n+1 : ℕ) := by
    funext k; simp only [machinTerm_real 239 k, push_cast]
  rw [hEq]; exact h

private lemma tendsto_q :
    Filter.Tendsto (fun m : ℕ => (q m : ℝ)) Filter.atTop (nhds (Real.pi - 3)) := by
  have hq : ∀ m : ℕ, (q m : ℝ) = 16 * (∑ k ∈ Finset.range m, (machinTerm 5 k : ℝ))
      - 4 * (∑ k ∈ Finset.range m, (machinTerm 239 k : ℝ)) - 3 := by
    intro m; unfold q; push_cast; ring
  have hlim : Filter.Tendsto (fun m : ℕ => (q m : ℝ)) Filter.atTop
      (nhds (16 * Real.arctan (1/5 : ℝ) - 4 * Real.arctan (1/239 : ℝ) - 3)) := by
    simp only [hq]
    exact ((hasSum_machinTerm_5.tendsto_sum_nat.const_mul 16).sub
      (hasSum_machinTerm_239.tendsto_sum_nat.const_mul 4)).sub tendsto_const_nhds
  have hmachin : (16 * Real.arctan (1/5 : ℝ) - 4 * Real.arctan (1/239 : ℝ) - 3 : ℝ) = Real.pi - 3
      := by
    linear_combination -4 * machin
  rwa [hmachin] at hlim


/-! Bits of a real number via integer floors -/

/- The `n`-th binary digit of a real `x`: `⌊2^n x⌋ - 2⌊2^(n-1) x⌋`. -/
noncomputable def bitR (n : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^n * x⌋ - 2 * ⌊(2:ℝ)^(n-1) * x⌋

private lemma floorQ_eq_floor_real (r : ℚ) : floorQ r = ⌊(r : ℝ)⌋ := by
  rw [show floorQ r = ⌊r⌋ from (Rat.floor_def').symm, Rat.floor_cast]

private lemma bit_eq_bitR (m n : ℕ) : piBit m n = bitR n (q m : ℝ) := by
  simp only [piBit, bitR, floorQ_eq_floor_real, push_cast]

private lemma two_pow_eq_two_mul {n : ℕ} (hn : 0 < n) : (2:ℝ)^n = 2 * (2:ℝ)^(n-1) := by
  rw [← pow_succ', Nat.sub_add_cancel hn]

lemma bitR_eq_floor_two_fract {n : ℕ} (hn : 0 < n) (x : ℝ) :
    bitR n x = ⌊2 * Int.fract ((2:ℝ)^(n-1) * x)⌋ := by
  unfold bitR
  rw [two_pow_eq_two_mul hn]
  have h2 : (2 * (2:ℝ)^(n-1)) * x
      = ((2 * ⌊(2:ℝ)^(n-1) * x⌋ : ℤ) : ℝ) + 2 * Int.fract ((2:ℝ)^(n-1) * x) := by
    have h := Int.floor_add_fract ((2:ℝ)^(n-1) * x)
    calc (2 * (2:ℝ)^(n-1)) * x = 2 * ((2:ℝ)^(n-1) * x) := by ring
      _ = 2 * ((⌊(2:ℝ)^(n-1) * x⌋ : ℝ) + Int.fract ((2:ℝ)^(n-1) * x)) := by rw [h]
      _ = ((2 * ⌊(2:ℝ)^(n-1) * x⌋ : ℤ) : ℝ) + 2 * Int.fract ((2:ℝ)^(n-1) * x) := by
        push_cast; ring
  rw [h2, Int.floor_intCast_add]; ring

lemma bitR_eq_one_iff {n : ℕ} (hn : 0 < n) (x : ℝ) :
    bitR n x = 1 ↔ 1/2 ≤ Int.fract ((2:ℝ)^(n-1) * x) := by
  rw [bitR_eq_floor_two_fract hn]
  have h0 : 0 ≤ Int.fract ((2:ℝ)^(n-1) * x) := Int.fract_nonneg _
  have h1 : Int.fract ((2:ℝ)^(n-1) * x) < 1 := Int.fract_lt_one _
  constructor
  · intro h
    rw [Int.floor_eq_iff] at h; push_cast at h; linarith [h.1]
  · intro h
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith


/-! Doubling-map facts -/

private lemma fract_two_mul_of_fract_lt_half {y : ℝ} (h : Int.fract y < 1 / 2) :
    Int.fract (2 * y) = 2 * Int.fract y := by
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg _
  have h1 : 2 * Int.fract y < 1 := by linarith
  have hfloor : ⌊2 * Int.fract y⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; exact Set.mem_Ico.mpr ⟨by linarith, h1⟩
  have hfl := Int.floor_add_fract y
  have h2y : (2:ℝ) * y = ((2 * ⌊y⌋ : ℤ) : ℝ) + 2 * Int.fract y := by
    calc (2:ℝ) * y = 2 * ((⌊y⌋ : ℝ) + Int.fract y) := by linear_combination -2 * hfl
      _ = ((2 * ⌊y⌋ : ℤ) : ℝ) + 2 * Int.fract y := by push_cast; ring
  have hfloor2 : ⌊(2:ℝ) * y⌋ = 2 * ⌊y⌋ := by
    rw [h2y, Int.floor_intCast_add, hfloor]; ring
  rw [← Int.self_sub_floor (2 * y), hfloor2, h2y]; push_cast; ring

private lemma irrational_two_pow_mul {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational ((2:ℝ)^n * x) := by
  have h : (2:ℝ)^n * x = ((2^n : ℚ) : ℝ) * x := by push_cast; ring
  rw [h]
  exact hx.ratCast_mul (pow_ne_zero n (by norm_num : (2:ℚ) ≠ 0))


/-! Stabilization of bits along a convergent sequence to an irrational limit -/

private lemma floor_eq_of_lt {y x : ℝ} {z : ℤ} (_hz_lt : (z : ℝ) < x) (_hx_lt : x < z + 1)
    (hy : |y - x| < min (x - z) (z + 1 - x)) : ⌊y⌋ = z := by
  rw [Int.floor_eq_iff]
  have h3 : |y - x| < x - z := lt_of_lt_of_le hy (min_le_left _ _)
  have h4 : |y - x| < z + 1 - x := lt_of_lt_of_le hy (min_le_right _ _)
  rw [abs_lt] at h3 h4; constructor <;> linarith

private lemma bitR_stabilizes {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n)
    {u : ℕ → ℝ} (hu : Filter.Tendsto u Filter.atTop (nhds x)) :
    ∀ᶠ m in Filter.atTop, bitR n (u m) = bitR n x := by
  have hx1 : Irrational ((2:ℝ)^(n-1) * x) := irrational_two_pow_mul hx (n-1)
  have hx2 : Irrational ((2:ℝ)^n * x) := irrational_two_pow_mul hx n
  set a := ⌊(2:ℝ)^(n-1) * x⌋ with ha_def
  set b := ⌊(2:ℝ)^n * x⌋ with hb_def
  have ha_lt : (a : ℝ) < (2:ℝ)^(n-1) * x :=
    (Int.floor_le _).lt_of_ne (hx1.ne_int a).symm
  have ha_lt1 : (2:ℝ)^(n-1) * x < a + 1 := Int.lt_floor_add_one _
  have hb_lt : (b : ℝ) < (2:ℝ)^n * x :=
    (Int.floor_le _).lt_of_ne (hx2.ne_int b).symm
  have hb_lt1 : (2:ℝ)^n * x < b + 1 := Int.lt_floor_add_one _
  have hcd : (2:ℝ)^n = 2 * (2:ℝ)^(n-1) := two_pow_eq_two_mul hn
  have hc_pos : (0:ℝ) < (2:ℝ)^(n-1) := by positivity
  have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
  set δ := min (min ((2:ℝ)^(n-1) * x - a) (a + 1 - (2:ℝ)^(n-1) * x))
    (min ((2:ℝ)^n * x - b) (b + 1 - (2:ℝ)^n * x)) with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def]
    exact lt_min (lt_min (sub_pos.mpr ha_lt) (by linarith))
      (lt_min (sub_pos.mpr hb_lt) (by linarith))
  have hev := (Metric.tendsto_nhds.mp hu) _ (div_pos hδ h2n)
  filter_upwards [hev] with m hm
  rw [Real.dist_eq] at hm
  have key1 : (2:ℝ)^(n-1) * |u m - x| < δ := by
    have h1 : (2:ℝ)^(n-1) * |u m - x| < (2:ℝ)^(n-1) * (δ / (2:ℝ)^n) :=
      mul_lt_mul_of_pos_left hm hc_pos
    have h2 : (2:ℝ)^(n-1) * (δ / (2:ℝ)^n) = δ / 2 := by
      rw [hcd, ← mul_div_assoc, show (2:ℝ) * (2:ℝ)^(n-1) = (2:ℝ)^(n-1) * 2 from mul_comm _ _,
        mul_div_mul_left δ 2 hc_pos.ne']
    rw [h2] at h1; linarith
  have key2 : (2:ℝ)^n * |u m - x| < δ := by
    have h1 : (2:ℝ)^n * |u m - x| < (2:ℝ)^n * (δ / (2:ℝ)^n) :=
      mul_lt_mul_of_pos_left hm h2n
    have h2 : (2:ℝ)^n * (δ / (2:ℝ)^n) = δ := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ δ h2n.ne']
    rw [h2] at h1; exact h1
  have habs1 : |(2:ℝ)^(n-1) * u m - (2:ℝ)^(n-1) * x| = (2:ℝ)^(n-1) * |u m - x| := by
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
  have habs2 : |(2:ℝ)^n * u m - (2:ℝ)^n * x| = (2:ℝ)^n * |u m - x| := by
    rw [← mul_sub, abs_mul, abs_of_pos h2n]
  have hfloor1 : ⌊(2:ℝ)^(n-1) * u m⌋ = a := by
    apply floor_eq_of_lt ha_lt ha_lt1; rw [habs1]
    exact lt_of_lt_of_le key1 (min_le_left _ _)
  have hfloor2 : ⌊(2:ℝ)^n * u m⌋ = b := by
    apply floor_eq_of_lt hb_lt hb_lt1; rw [habs2]
    exact lt_of_lt_of_le key2 (min_le_right _ _)
  rw [bitR, bitR, hfloor1, hfloor2]


/-! An irrational number has infinitely many 1-bits in its binary expansion -/

private lemma exists_bitR_eq_one_gt {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ n, N < n ∧ bitR n x = 1 := by
  by_contra hcon
  push Not at hcon
  have hfract : ∀ j : ℕ, N ≤ j → Int.fract ((2:ℝ)^j * x) < 1/2 := by
    intro j hj
    have h1 : bitR (j+1) x ≠ 1 := hcon (j+1) (by omega)
    rw [ne_eq, bitR_eq_one_iff (by omega : 0 < j+1) x, show (j+1 : ℕ) - 1 = j from by omega] at h1
    exact not_le.mp h1
  have hiter : ∀ k : ℕ, Int.fract ((2:ℝ)^(N+k) * x) = (2:ℝ)^k * Int.fract ((2:ℝ)^N * x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : (2:ℝ)^(N+(k+1)) * x = 2 * ((2:ℝ)^(N+k) * x) := by
        rw [Nat.add_succ, pow_succ]; ring
      rw [hpow, fract_two_mul_of_fract_lt_half (hfract (N+k) (by omega)), ih]; ring
  have hf0 : Int.fract ((2:ℝ)^N * x) = 0 := by
    by_contra hne
    have hfpos : 0 < Int.fract ((2:ℝ)^N * x) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / Int.fract ((2:ℝ)^N * x))
      (by norm_num : 1 < (2:ℝ))
    have hk' : 1 ≤ (2:ℝ)^k * Int.fract ((2:ℝ)^N * x) := by
      rw [div_lt_iff₀ hfpos] at hk; exact le_of_lt hk
    have hbound : Int.fract ((2:ℝ)^(N+k) * x) < 1 := Int.fract_lt_one _
    rw [hiter k] at hbound; linarith
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hf0
  have hx_eq : x = (z : ℝ) / (2:ℝ)^N := by
    apply (eq_div_iff (by positivity : (2:ℝ)^N ≠ 0)).mpr
    rw [mul_comm, hz]
  have hcast : (((z : ℚ) / (2^N : ℚ) : ℚ) : ℝ) = (z : ℝ) / (2:ℝ)^N := by push_cast; ring
  exact hx.ne_rat _ (hx_eq.trans hcast.symm)

private lemma fract_two_mul_of_fract_ge_half {y : ℝ} (h : 1 / 2 ≤ Int.fract y) :
    Int.fract (2 * y) = 2 * Int.fract y - 1 := by
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg _
  have hfloor' : ⌊2 * Int.fract y - 1⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; constructor <;> linarith [Int.fract_lt_one y]
  have hfl := Int.floor_add_fract y
  have h2y : (2:ℝ) * y = ((2 * ⌊y⌋ + 1 : ℤ) : ℝ) + (2 * Int.fract y - 1) := by
    calc (2:ℝ) * y = 2 * ((⌊y⌋ : ℝ) + Int.fract y) := by linear_combination -2 * hfl
      _ = ((2 * ⌊y⌋ : ℤ) : ℝ) + 2 * Int.fract y := by push_cast; ring
      _ = ((2 * ⌊y⌋ + 1 : ℤ) : ℝ) + (2 * Int.fract y - 1) := by push_cast; ring
  have hfloor2 : ⌊(2:ℝ) * y⌋ = 2 * ⌊y⌋ + 1 := by
    rw [h2y, Int.floor_intCast_add, hfloor']; ring
  rw [← Int.self_sub_floor (2 * y), hfloor2, h2y]; push_cast; ring

/-- The `n`-th binary digit is `0` iff the fractional part of `2^(n-1)·x` is `< 1/2`. -/
lemma bitR_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : ℝ) :
    bitR n x = 0 ↔ Int.fract ((2:ℝ)^(n-1) * x) < 1 / 2 := by
  rw [bitR_eq_floor_two_fract hn x]
  constructor
  · intro h
    rw [Int.floor_eq_zero_iff] at h; linarith [h.2]
  · intro h
    rw [Int.floor_eq_zero_iff]
    constructor <;> linarith [Int.fract_nonneg ((2:ℝ)^(n-1) * x)]

/-- **Every** real number has infinitely many 0-bits in its (floor-based) binary
    expansion: if the bits were eventually all 1, the fractional parts
    `fract(2^j·x)` would stay `≥ 1/2` forever, and iterating
    `fract(2y) = 2·fract(y) − 1` would drive them negative — impossible.
    Unlike the 1-bit statement, this needs no irrationality hypothesis. -/
theorem exists_bitR_eq_zero_gt (x : ℝ) (N : ℕ) : ∃ n, N < n ∧ bitR n x = 0 := by
  by_contra hcon
  push Not at hcon
  have hfract : ∀ j : ℕ, N ≤ j → 1 / 2 ≤ Int.fract ((2:ℝ)^j * x) := by
    intro j hj
    have h1 : bitR (j+1) x ≠ 0 := hcon (j+1) (by omega)
    rw [ne_eq, bitR_eq_zero_iff (by omega : 0 < j+1) x, show (j+1 : ℕ) - 1 = j from by omega] at h1
    exact le_of_not_gt h1
  have hiter : ∀ k : ℕ, Int.fract ((2:ℝ)^(N+k) * x)
      = 1 - (2:ℝ)^k * (1 - Int.fract ((2:ℝ)^N * x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : (2:ℝ)^(N+(k+1)) * x = 2 * ((2:ℝ)^(N+k) * x) := by
        rw [Nat.add_succ, pow_succ]; ring
      rw [hpow, fract_two_mul_of_fract_ge_half (hfract (N+k) (by omega)), ih]; ring
  have hf_lt_one : Int.fract ((2:ℝ)^N * x) < 1 := Int.fract_lt_one _
  have hf_pos : 0 < 1 - Int.fract ((2:ℝ)^N * x) := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - Int.fract ((2:ℝ)^N * x)))
    (by norm_num : 1 < (2:ℝ))
  rw [div_lt_iff₀ hf_pos] at hk
  have hbound : 0 ≤ Int.fract ((2:ℝ)^(N+k) * x) := Int.fract_nonneg _
  rw [hiter k] at hbound; linarith

/-- Public form of the 1-bit density lemma: an irrational number has
    infinitely many 1-bits in its binary expansion. -/
theorem irrational_exists_bitR_eq_one_gt {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ n, N < n ∧ bitR n x = 1 :=
  exists_bitR_eq_one_gt hx N


/-! ### piNatSet and its properties, required to define piMinusThree -/

/-- Positions n > 0 where the binary expansion of π-3 has a 1 that stabilizes
    along the rational approximants q m. -/
def piNatSet : Set ℕ := {n | 0 < n ∧ ∃ M, ∀ m, M ≤ m → piBit m n = 1}

private lemma hirr_pi : Irrational (Real.pi - 3) := by
  simpa using irrational_pi.sub_intCast 3

lemma mem_piNatSet_iff {n : ℕ} (hn : 0 < n) :
    n ∈ piNatSet ↔ bitR n (Real.pi - 3) = 1 := by
  constructor
  · intro h
    obtain ⟨_, M, hM⟩ := h
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp (bitR_stabilizes hirr_pi hn tendsto_q)
    have hb := hM (max M M') (le_max_left _ _)
    have hs := hM' (max M M') (le_max_right _ _)
    rw [bit_eq_bitR, hs] at hb; exact hb
  · intro h
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (bitR_stabilizes hirr_pi hn tendsto_q)
    exact ⟨hn, M, fun m hm => by rw [bit_eq_bitR, hM m hm, h]⟩

/-- The 1-bit positions of π−3 form an infinite set (π is irrational). -/
lemma piNatSet_infinite : (piNatSet).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hbit⟩ := exists_bitR_eq_one_gt hirr_pi a
  refine ⟨n, ?_, hn⟩
  rw [mem_piNatSet_iff (by omega)]; exact hbit

/-- The set of positive positions where the binary expansion of π−3 has a 0. -/
def piNatSetZeros : Set ℕ := {n | 0 < n ∧ bitR n (Real.pi - 3) = 0}

/-- The 0-bit positions of π−3 form an infinite set (holds for *every* real). -/
theorem piNatSetZeros_infinite : (piNatSetZeros).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hbit⟩ := exists_bitR_eq_zero_gt (Real.pi - 3) a
  exact ⟨n, by rw [piNatSetZeros]; exact ⟨by omega, hbit⟩, hn⟩

/-- The real number whose binary expansion encodes piNatSet. -/
noncomputable def piMinusThree : ℝ := infiniteNatSetToReal ⟨piNatSet, piNatSet_infinite⟩

def piNatSetPrimeDivisors : Set ℕ := primeDivisors (piNatSet : Set ℕ)


/-! ## e - 2 (fractional part of e) -/

/-- The set of positive positions where the binary expansion of e-2 has a 1. -/
def eNatSet : Set Nat := {n | 0 < n ∧ bitR n (Real.exp 1 - 2) = 1}

/-- Lemmas establishing that the nat set representing e - 2 is infinite -/
lemma two_lt_exp_one : 2 < Real.exp 1 := by
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : 0 < 4)
  have h_bound : (∑ m ∈ Finset.range 4, (1:ℝ)^m / (Nat.factorial m : ℝ)) +
      (1:ℝ)^4 * ((4:ℕ)+1 : ℝ) / ((Nat.factorial 4 : ℝ) * (4:ℝ)) < 3 := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma hasSum_exp_one :
  HasSum (fun n : ℕ => (1 : ℝ) / (Nat.factorial n : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma factorial_mul_pow_le_factorial_add {n k : ℕ} :
    (Nat.factorial (n+1) : ℝ) * ((n+1 : ℝ) ^ k) ≤ (Nat.factorial (n+1+k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_eq : (Nat.factorial (n+1+(k+1)) : ℝ) = (Nat.factorial (n+1+k) : ℝ) * ((n+1+k+1 : ℕ) : ℝ)
      := by
      rw [show n+1+(k+1) = (n+1+k)+1 by omega, Nat.factorial_succ, Nat.cast_mul]; ring
    rw [h_eq, pow_succ]
    calc
      (Nat.factorial (n+1) : ℝ) * ((n+1 : ℝ) ^ k * (n+1 : ℝ))
          = ((Nat.factorial (n+1) : ℝ) * ((n+1 : ℝ) ^ k)) * (n+1 : ℝ) := by ring
      _ ≤ (Nat.factorial (n+1+k) : ℝ) * (n+1 : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ (Nat.factorial (n+1+k) : ℝ) * ((n+1+k+1 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast; exact mod_cast (by omega : n+1 ≤ n+1+k+1)

set_option linter.flexible false in
private lemma tail_term_bound {n k : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) ≤ ((1 : ℝ) / (n+1 : ℝ)) ^ (k+1) := by
  rw [add_comm k (n+1), div_pow, one_pow]
  have h_pos_fact : 0 < (Nat.factorial (n+1+k) : ℝ) := mod_cast Nat.factorial_pos _
  have h_pos_pow : 0 < ((n+1 : ℝ) ^ (k+1)) := by positivity
  rw [div_le_div_iff₀ h_pos_fact h_pos_pow]
  simp
  have h_fact_le := factorial_mul_pow_le_factorial_add (n := n) (k := k)
  calc
    (n.factorial : ℝ) * ((n+1 : ℝ) ^ (k+1))
        = ((n.factorial : ℝ) * (n+1 : ℝ)) * ((n+1 : ℝ) ^ k) := by ring
    _ = (Nat.factorial (n+1) : ℝ) * ((n+1 : ℝ) ^ k) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    _ ≤ (Nat.factorial (n+1+k) : ℝ) := h_fact_le

set_option linter.flexible false in
/-- The base of the natural logarithm is irrational (Fourier's classic proof). -/
lemma exp_one_irrational : Irrational (Real.exp 1) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h_eq
  set n := max 2 (Int.natAbs b) with hn_def
  have hn_pos : 0 < n := by rw [hn_def]; exact lt_max_of_lt_left (by norm_num)
  have hb_le_n : (Int.natAbs b : ℕ) ≤ n := by rw [hn_def]; exact le_max_right _ _
  have h_div : (b : ℤ) ∣ (n.factorial : ℤ) := by
    have h_nat : (Int.natAbs b : ℕ) ∣ (n.factorial : ℕ) :=
      Nat.dvd_factorial (Int.natAbs_pos.mpr hb) hb_le_n
    have h_nat' : (Int.natAbs b : ℤ) ∣ (n.factorial : ℤ) := by exact mod_cast h_nat
    have h_self : (b : ℤ) ∣ (Int.natAbs b : ℤ) := Int.dvd_natAbs.mpr (dvd_refl b)
    exact h_self.trans h_nat'
  have h_int : ∃ z : ℤ, (n.factorial : ℝ) * Real.exp 1 = (z : ℝ) := by
    rw [h_eq]
    rcases h_div with ⟨k, hk⟩
    use a * k
    push_cast
    field_simp [show (b : ℝ) ≠ 0 from by exact mod_cast hb]
    have hk' : (n.factorial : ℝ) = (b : ℝ) * (k : ℝ) := by exact mod_cast hk
    rw [hk']; ring
  rcases h_int with ⟨z, hz⟩
  have h_series := hasSum_exp_one
  have h_mul_hasSum : HasSum (fun k : ℕ => (n.factorial : ℝ) / (Nat.factorial k : ℝ))
      ((n.factorial : ℝ) * Real.exp 1) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h_series.mul_left (n.factorial : ℝ)
  have h_summable : Summable (fun k : ℕ => (n.factorial : ℝ) / (Nat.factorial k : ℝ)) :=
    h_mul_hasSum.summable
  have h_split := Summable.sum_add_tsum_nat_add (n+1) h_summable
  have h_total : (n.factorial : ℝ) * Real.exp 1 =
      (∑ k ∈ Finset.range (n+1), (n.factorial : ℝ) / (Nat.factorial k : ℝ)) +
      ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) := by
    linarith [h_split, h_mul_hasSum.tsum_eq]
  have h_fin_int : ∃ m : ℤ, (∑ k ∈ Finset.range (n+1),
      (n.factorial : ℝ) / (Nat.factorial k : ℝ)) = (m : ℝ) := by
    have h_each : ∀ k, k < n+1 → ∃ z : ℤ,
        (n.factorial : ℝ) / (Nat.factorial k : ℝ) = (z : ℝ) := by
      intro k hk
      have hk_le_n : k ≤ n := by omega
      have h_dvd : (Nat.factorial k : ℕ) ∣ (n.factorial : ℕ) :=
        Nat.factorial_dvd_factorial hk_le_n
      rcases h_dvd with ⟨z, hz⟩
      use (z : ℤ)
      have h_eq' : (n.factorial : ℝ) = (Nat.factorial k : ℝ) * (z : ℝ) := by
        rw [← Nat.cast_mul, hz, Nat.cast_mul]
      rw [h_eq']
      field_simp [show (Nat.factorial k : ℝ) ≠ 0 from mod_cast Nat.factorial_ne_zero k]
      simp
    let f : ℕ → ℤ := fun k =>
      if h : k < n+1 then (Classical.choose (h_each k h)) else 0
    have hf : ∀ k, k < n+1 → (n.factorial : ℝ) / (Nat.factorial k : ℝ) = (f k : ℝ) := by
      intro k hk; dsimp [f]; rw [dite_eq_left hk]
      exact Classical.choose_spec (h_each k hk)
    use ∑ k ∈ Finset.range (n+1), f k
    calc
      (∑ k ∈ Finset.range (n+1), (n.factorial : ℝ) / (Nat.factorial k : ℝ))
          = (∑ k ∈ Finset.range (n+1), (f k : ℝ)) :=
            Finset.sum_congr rfl (fun k hk => by
              rw [Finset.mem_range] at hk; rw [hf k hk])
      _ = ((∑ k ∈ Finset.range (n+1), f k : ℤ) : ℝ) := by push_cast; rfl
  rcases h_fin_int with ⟨m, hm⟩
  have h_tail_pos : 0 < ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) := by
    have h_nonneg : ∀ k, 0 ≤ (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) := by
      intro k; positivity
    have h_first_pos : 0 < (n.factorial : ℝ) / (Nat.factorial (0 + (n+1))) := by
      simp; positivity
    have h_summable_tail : Summable (fun k : ℕ =>
        (n.factorial : ℝ) / (Nat.factorial (k + (n+1)))) :=
      h_summable.comp_injective (fun a b h => by omega)
    have h_le : (n.factorial : ℝ) / (Nat.factorial (0 + (n+1))) ≤
        ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) := by
      have := Summable.sum_le_tsum (Finset.range 1) (fun k hk => h_nonneg k) h_summable_tail
      simpa [Finset.sum_range_one] using this
    exact lt_of_lt_of_le h_first_pos h_le
  have h_tail_lt_one : ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) < 1 := by
    have h_bound : ∀ k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) ≤
        ((1 : ℝ) / (n+1 : ℝ)) ^ (k+1) := fun k => tail_term_bound hn_pos (k := k)
    have h_geo : Summable (fun k : ℕ => ((1 : ℝ) / (n+1 : ℝ)) ^ (k+1)) := by
      have h : Summable (fun k : ℕ => ((1 : ℝ) / (n+1 : ℝ)) ^ k) := by
        apply summable_geometric_of_lt_one (by positivity)
        refine (div_lt_one ?_).mpr ?_
        · positivity
        · have : (1:ℝ) < n+1 := by
            have : (0:ℝ) < n := mod_cast hn_pos; linarith
          linarith
      exact h.comp_injective Nat.succ_injective
    have h_summable_tail : Summable (fun k : ℕ =>
        (n.factorial : ℝ) / (Nat.factorial (k + (n+1)))) :=
      h_summable.comp_injective (fun a b h => by omega)
    have h_tsum_le : ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) ≤
        ∑' k, ((1 : ℝ) / (n+1 : ℝ)) ^ (k+1) :=
      Summable.tsum_le_tsum h_bound h_summable_tail h_geo
    have h_geo_sum : ∑' k, ((1 : ℝ) / (n+1 : ℝ)) ^ (k+1) = 1 / (n : ℝ) := by
      set x := (1 : ℝ) / (n+1 : ℝ) with hx_def
      have hx_pos : 0 ≤ x := by positivity
      have hx_lt_one : x < 1 := by
        rw [hx_def]
        refine (div_lt_one ?_).mpr ?_
        · positivity
        · have : (1:ℝ) < n+1 := by
            have : (0:ℝ) < n := mod_cast hn_pos; linarith
          linarith
      have h := tsum_geometric_of_lt_one hx_pos hx_lt_one
      calc
        ∑' k, x ^ (k+1) = ∑' k, x ^ k * x := by simp [pow_succ]
        _ = (∑' k, x ^ k) * x := tsum_mul_right
        _ = (1 - x)⁻¹ * x := by rw [h]
        _ = x / (1 - x) := by rw [div_eq_mul_inv, mul_comm]
        _ = 1 / (n : ℝ) := by
          rw [hx_def]
          field_simp [show (n : ℝ) ≠ 0 from mod_cast hn_pos.ne']; ring
    rw [h_geo_sum] at h_tsum_le
    have h_one_div_n_lt_one : 1 / (n : ℝ) < 1 := by
      have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact mod_cast (by omega : 1 < n)
      exact (div_lt_one (by exact mod_cast hn_pos)).mpr hn_gt_one
    linarith
  rw [hz, hm] at h_total
  have h_diff : (z : ℝ) - (m : ℝ) = ∑' k, (n.factorial : ℝ) / (Nat.factorial (k + (n+1))) := by
    linarith
  have h_int_diff : (z : ℝ) - (m : ℝ) = ((z - m : ℤ) : ℝ) := by simp
  rw [h_int_diff] at h_diff
  rw [← h_diff] at h_tail_pos h_tail_lt_one
  have h_no_int : ∀ w : ℤ, ¬ ((w : ℝ) > 0 ∧ (w : ℝ) < 1) := by
    intro w ⟨hw_pos, hw_lt_one⟩
    have h_cases : (w : ℤ) ≤ 0 ∨ 1 ≤ (w : ℤ) := by omega
    rcases h_cases with (h | h)
    · have : (w : ℝ) ≤ 0 := mod_cast h; linarith
    · have : (1 : ℝ) ≤ (w : ℝ) := mod_cast h; linarith
  exact h_no_int (z - m) ⟨h_tail_pos, h_tail_lt_one⟩

/-- The 1-bit positions of e−2 form an infinite set (e is irrational). -/
lemma eNatSet_infinite : (eNatSet).Infinite := by
  have hirr : Irrational (Real.exp 1 - 2) := exp_one_irrational.sub_intCast 2
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hbit⟩ := exists_bitR_eq_one_gt hirr a
  refine ⟨n, ?_, hn⟩
  rw [eNatSet]; exact ⟨by omega, hbit⟩

/-- The set of positive positions where the binary expansion of e−2 has a 0. -/
def eNatSetZeros : Set ℕ := {n | 0 < n ∧ bitR n (Real.exp 1 - 2) = 0}

/-- The 0-bit positions of e−2 form an infinite set (holds for *every* real). -/
theorem eNatSetZeros_infinite : (eNatSetZeros).Infinite := by
  have hirr : Irrational (Real.exp 1 - 2) := exp_one_irrational.sub_intCast 2
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hbit⟩ := exists_bitR_eq_zero_gt (Real.exp 1 - 2) a
  exact ⟨n, by rw [eNatSetZeros]; exact ⟨by omega, hbit⟩, hn⟩

/-- The real number whose binary expansion encodes eNatSet. -/
noncomputable def eMinusTwo : ℝ := infiniteNatSetToReal ⟨eNatSet, eNatSet_infinite⟩

def eNatSetPrimeDivisors : Set ℕ := primeDivisors (eNatSet : Set ℕ)

end Defs


namespace HolarchicNatSetTest

open HolarchicNatSet.Defs

-- Test imported holarchic set definitions with finite nat sets

private def s1 : Set Nat := {1}
private def s2 : Set Nat := {1, 2}
private def s3 : Set Nat := {1, 2, 3}
private def s4 : Set Nat := {4}

private def s : Set (Set Nat) := { s1, s2, s3 }

example : holonicallyIntersect s1 s2 := by
  unfold holonicallyIntersect whollyIntersect nested s1 s2
  simp [Set.disjoint_iff, Set.eq_empty_iff_forall_notMem]

example : whollyIntersect s1 s2 := by
  unfold whollyIntersect nested s1 s2
  simp

example : holarchic s := by
  unfold holarchic holonicInContext holonicallyIntersect whollyIntersect nested s s1 s2 s3
  simp

-- Verify that imported holarchic set definition agrees with simpler definition for finite nat sets

private def holarchicNat (C : Set (Set Nat)) : Prop :=
     ∀ s ∈ C, ∀ t ∈ C, (s ⊆ t) ∨ (t ⊆ s) ∨ (Disjoint s t)

example : holarchicNat set_of_all_nat_singletons := by
  unfold holarchicNat set_of_all_nat_singletons
  grind

end HolarchicNatSetTest

end HolarchicNatSet
