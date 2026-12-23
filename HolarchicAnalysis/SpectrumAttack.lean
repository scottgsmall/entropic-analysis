/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.SpectrumReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Attacking the divergence hypothesis: reduced targets and digit structure

Task 1 (`SpectrumReduction.lean`) reduced "prime spectrum of `x` is infinite" to:
**the partial reciprocal sums of 1-bit positions are unbounded.**  This file:

1. discharges the side conditions for `x = e−2` and `x = π−3` (bounds + irrationality,
   using the repo's `exp_one_irrational` and mathlib's `irrational_pi`), leaving the
   unbounded-reciprocal-sums hypothesis as the single precisely-stated remaining goal;
2. proves the structural digit lemmas that any divergence proof must go through:
   - `floor_pow_succ_sub_two_floor`: one-step floor recurrence `G(j+1) − 2G(j) = bitR (j+1)`;
   - `floor_pow_add_eq`: weighted bit identity `G(m+L) = 2^L·G(m) + Σ 2^(L−1−i)·bit`;
   - `zero_run_iff_floor_eq` / `zero_run_iff_dyadic_approx`: **a run of `L` zero bits
     starting at position `m` is exactly a dyadic approximation of quality
     `2^-(m+L)`** — so bounding zero-runs is a Diophantine approximation question.

Honest status: proving the divergence hypothesis for `e−2` remains open.  The
zero-run lemma shows why: long zero-runs are extremely good dyadic approximations,
and the known irrationality measure of `e` (= 2) only bounds run length by
`L ≤ (1+ε)m`, which yields merely `B(X) ≥ c·log X` one-bits — far short of the
`B(X) ≥ c·X/log X` needed for divergence of `Σ bit_m/m`.  A proof needs new
structure from the factorial series.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace SpectrumReduction

open Finset
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-! ### 1. Side conditions for `e−2` and `π−3` -/

lemma eMinusTwo_pos : 0 < Real.exp 1 - 2 := by
  have h := Real.exp_one_gt_d9
  linarith

lemma eMinusTwo_lt_one : Real.exp 1 - 2 < 1 := by
  have h := Real.exp_one_lt_d9
  linarith

lemma eMinusTwo_nonneg : 0 ≤ Real.exp 1 - 2 := le_of_lt eMinusTwo_pos

lemma piMinusThree_pos : 0 < Real.pi - 3 := by
  linarith [Real.pi_gt_three]

lemma piMinusThree_lt_one : Real.pi - 3 < 1 := by
  linarith [Real.pi_lt_four]

lemma piMinusThree_nonneg : 0 ≤ Real.pi - 3 := le_of_lt piMinusThree_pos

lemma irrational_eMinusTwo : Irrational (Real.exp 1 - 2) :=
  exp_one_irrational.sub_intCast 2

lemma irrational_piMinusThree : Irrational (Real.pi - 3) :=
  irrational_pi.sub_intCast 3

/-! ### 2. The reduced targets: one precisely-stated hypothesis each -/

/-- **Reduced target for `e−2`.** If the partial reciprocal sums of the 1-bit
positions of `e−2` are unbounded, then `primeSpectrumOfReal (e−2)` is infinite.
The hypothesis is the single remaining goal of the whole program. -/
theorem infinite_spectrum_eMinusTwo_of_unbounded_bit_sums
    (hub : ∀ C : ℝ, ∃ X : ℕ,
      C < ∑ m ∈ (Icc 1 X).filter (fun m => bitR m (Real.exp 1 - 2) = 1), (1 / m : ℝ)) :
    (primeSpectrumOfReal (Real.exp 1 - 2)).Infinite :=
  infinite_spectrum_of_unbounded_bit_reciprocal_sums
    eMinusTwo_nonneg eMinusTwo_lt_one irrational_eMinusTwo hub

/-- **Reduced target for `π−3`.** Same reduction, specialized to `π−3`. -/
theorem infinite_spectrum_piMinusThree_of_unbounded_bit_sums
    (hub : ∀ C : ℝ, ∃ X : ℕ,
      C < ∑ m ∈ (Icc 1 X).filter (fun m => bitR m (Real.pi - 3) = 1), (1 / m : ℝ)) :
    (primeSpectrumOfReal (Real.pi - 3)).Infinite :=
  infinite_spectrum_of_unbounded_bit_reciprocal_sums
    piMinusThree_nonneg piMinusThree_lt_one irrational_piMinusThree hub

/-! ### 3. Digit structure: the floor recurrence and the weighted bit identity -/

/-- One-step floor recurrence (in `ℝ`): `G(j+1) − 2·G(j) = bitR (j+1) x` where
`G(j) = ⌊2^j·x⌋`. -/
lemma floor_pow_succ_sub_two_floor (x : ℝ) (j : ℕ) :
    (⌊(2:ℝ)^(j+1) * x⌋ : ℝ) - 2 * (⌊(2:ℝ)^j * x⌋ : ℝ) = (bitR (j+1) x : ℝ) := by
  have h : bitR (j+1) x = ⌊(2:ℝ)^(j+1) * x⌋ - 2 * ⌊(2:ℝ)^(j+1-1) * x⌋ := rfl
  rw [h]
  push_cast
  rfl

/-- **Weighted bit identity** (in `ℝ`): `G(m+L) = 2^L·G(m) + Σ_{i<L} 2^(L−1−i)·bitR (m+1+i) x`
where `G(j) = ⌊2^j·x⌋`.  The sum is the weighted count of 1-bits in positions
`m+1, …, m+L`. -/
lemma floor_pow_add_eq (x : ℝ) (m L : ℕ) :
    (⌊(2:ℝ)^(m+L) * x⌋ : ℝ) = 2^L * (⌊(2:ℝ)^m * x⌋ : ℝ) +
      ∑ i ∈ range L, (2:ℝ)^(L-1-i) * (bitR (m+1+i) x : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hone := floor_pow_succ_sub_two_floor x (m+L)
      have hstep : (⌊(2:ℝ)^(m+(L+1)) * x⌋ : ℝ) =
          2 * (⌊(2:ℝ)^(m+L) * x⌋ : ℝ) + (bitR (m+L+1) x : ℝ) := by
        rw [show m+(L+1) = (m+L)+1 by omega]
        linarith
      rw [hstep, ih, Finset.sum_range_succ, mul_add]
      have hlast : (2:ℝ)^(L+1-1-L) * (bitR (m+1+L) x : ℝ) = (bitR (m+L+1) x : ℝ) := by
        have hz : L+1-1-L = 0 := by omega
        rw [hz, pow_zero, one_mul]
        congr 2
        omega
      rw [hlast]
      have hsum : 2 * (∑ i ∈ range L, (2:ℝ)^(L-1-i) * (bitR (m+1+i) x : ℝ)) =
          ∑ i ∈ range L, (2:ℝ)^(L+1-1-i) * (bitR (m+1+i) x : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hexp : L+1-1-i = (L-1-i)+1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsum, pow_succ]
      ring

/-! ### 4. Zero-runs are dyadic approximations -/

/-- **Zero-run lemma** (in `ℝ`). For `x ∈ [0,1)` and `m ≥ 1`: the bits at positions
`m+1, …, m+L` are all zero iff `G(m+L) = 2^L·G(m)` where `G(j) = ⌊2^j·x⌋`. -/
lemma zero_run_iff_floor_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {m L : ℕ} (hm : 1 ≤ m) :
    (∀ j, m < j → j ≤ m + L → bitR j x = 0) ↔
    (⌊(2:ℝ)^(m+L) * x⌋ : ℝ) = 2^L * (⌊(2:ℝ)^m * x⌋ : ℝ) := by
  rw [floor_pow_add_eq x m L]
  constructor
  · intro h
    have hsum : ∑ i ∈ range L, (2:ℝ)^(L-1-i) * (bitR (m+1+i) x : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      have hb : bitR (m+1+i) x = 0 := h (m+1+i) (by omega) (by omega)
      rw [hb]
      norm_num
    rw [hsum, add_zero]
  · intro heq
    have hsum : ∑ i ∈ range L, (2:ℝ)^(L-1-i) * (bitR (m+1+i) x : ℝ) = 0 := by linarith
    have hnonneg : ∀ i ∈ range L, 0 ≤ (2:ℝ)^(L-1-i) * (bitR (m+1+i) x : ℝ) := by
      intro i hi
      have hb := bitR_mem_zero_one hx0 hx1 (show 0 < m+1+i by omega)
      rcases hb with (hb | hb) <;> rw [hb] <;> norm_num
    intro j hj1 hj2
    have hi : j - m - 1 ∈ range L := by
      rw [Finset.mem_range]
      omega
    have hidx : m + 1 + (j - m - 1) = j := by omega
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum (j-m-1) hi
    rw [hidx] at hterm
    have hcoeff : (0:ℝ) < (2:ℝ)^(L-1-(j-m-1)) := by positivity
    have hbitR : (bitR j x : ℝ) = 0 := by
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hterm with (hc | hb)
      · exfalso; linarith
      · exact hb
    exact_mod_cast hbitR

/-- **Zero-runs are dyadic approximations.** A run of `L` zero bits at positions
`m+1, …, m+L` (with `m ≥ 1`) holds iff `x` lies in the half-open dyadic interval
`[k/2^m, k/2^m + 2^-(m+L))` with `k = ⌊2^m·x⌋` — i.e. `x` is within `2^-(m+L)`
above the dyadic `k/2^m`.  So bounding zero-run lengths is exactly a Diophantine
approximation question about dyadic rationals. -/
lemma zero_run_iff_dyadic_approx {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {m L : ℕ} (hm : 1 ≤ m) :
    (∀ j, m < j → j ≤ m + L → bitR j x = 0) ↔
    ∃ k : ℤ, (k : ℝ) / 2^m ≤ x ∧ x < (k : ℝ) / 2^m + 1 / (2:ℝ)^(m+L) := by
  rw [zero_run_iff_floor_eq hx0 hx1 hm]
  set k := ⌊(2:ℝ)^m * x⌋ with hk
  have h2m : (0:ℝ) < 2^m := by positivity
  have h2mL : (0:ℝ) < 2^(m+L) := by positivity
  have hpow : (2:ℝ)^(m+L) = 2^m * 2^L := by rw [pow_add]
  constructor
  · intro heq
    refine ⟨k, ?_, ?_⟩
    · -- (k:ℝ)/2^m ≤ x
      rw [div_le_iff₀ h2m]
      have hfl := Int.floor_le ((2:ℝ)^m * x)
      rw [← hk] at hfl
      nlinarith
    · -- x < k/2^m + 1/2^(m+L)
      have hlt := Int.lt_floor_add_one ((2:ℝ)^(m+L) * x)
      rw [heq] at hlt
      have hdiv : x < ((2:ℝ)^L * (k : ℝ) + 1) / (2:ℝ)^(m+L) :=
        (lt_div_iff₀ h2mL).mpr (by nlinarith)
      have heq2 : ((2:ℝ)^L * (k : ℝ) + 1) / (2:ℝ)^(m+L) =
          (k : ℝ) / 2^m + 1 / (2:ℝ)^(m+L) := by
        rw [hpow]
        field_simp [h2m.ne', h2mL.ne']
      rwa [heq2] at hdiv
  · rintro ⟨k', hklo, hkhi⟩
    have hkmℤ : ⌊(2:ℝ)^m * x⌋ = k' := by
      rw [Int.floor_eq_iff]
      constructor
      · have h := (div_le_iff₀ h2m).mp hklo
        nlinarith
      · have hone : 1 / (2:ℝ)^(m+L) ≤ 1 / 2^m := by
          have hp : (2:ℝ)^m ≤ 2^(m+L) :=
            pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega : m ≤ m + L)
          exact (one_div_le_one_div h2mL h2m).mpr hp
        have hupper : x < (k' : ℝ) / 2^m + 1 / 2^m := by linarith
        have hsum : (k' : ℝ) / 2^m + 1 / 2^m = ((k' : ℝ) + 1) / 2^m := by ring
        rw [hsum] at hupper
        have h := (lt_div_iff₀ h2m).mp hupper
        nlinarith
    have hkm : (⌊(2:ℝ)^m * x⌋ : ℝ) = (k' : ℝ) := by exact_mod_cast hkmℤ
    rw [hkm]
    have hbigℤ : ⌊(2:ℝ)^(m+L) * x⌋ = 2^L * k' := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · -- (2^L * k' : ℝ) ≤ 2^(m+L) * x
        have h := (div_le_iff₀ h2m).mp hklo
        rw [hpow]
        nlinarith
      · -- 2^(m+L) * x < (2^L * k' : ℝ) + 1
        have heq2 : (k' : ℝ) / 2^m + 1 / (2:ℝ)^(m+L) =
            ((2:ℝ)^L * (k' : ℝ) + 1) / (2:ℝ)^(m+L) := by
          rw [hpow]
          field_simp [h2m.ne', h2mL.ne']
        rw [heq2] at hkhi
        have h := (lt_div_iff₀ h2mL).mp hkhi
        rw [hpow] at h ⊢
        nlinarith
    exact_mod_cast hbigℤ

end SpectrumReduction
