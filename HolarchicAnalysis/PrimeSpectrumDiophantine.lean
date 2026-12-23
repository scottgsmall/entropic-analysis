/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import HolarchicAnalysis.HolarchicNatSetDefs

/-!
# Diophantine Constraints on Binary Digits: Zero-Runs and Multiplicative Gaps

This module formalizes Diophantine infrastructure for the open problems
summarized in `papers/prime-spectra-status.md`.

## The zero-run lemma

If bits `m+1, ..., m+L` of `x` are all 0, then `x` admits the dyadic
rational approximation `a / 2^m` (with `a = ⌊2^m x⌋`) with error
`< 2^-(m+L)` (`zeroRun_abs_approx`).  Long zero-runs therefore give
unusually good dyadic approximations.

## The conditional multiplicative-gap theorem

If `x` satisfies a **dyadic Diophantine condition** with exponent `μ₀`
(`DyadicDio x μ₀ c`: every dyadic rational stays at distance
`≥ c·2^(-μ₀·m)` — the restriction of "irrationality measure `≤ μ₀`" to
dyadic denominators, which is all the zero-run argument needs), then
zero-runs are bounded: for every `ε > 0`, eventually every zero-run
starting at `m` has length `L < (μ₀ - 1 + ε)·m`
(`zeroRun_length_bound_of_dyadicDio`).  Contrapositively, every interval
`(m, (μ₀ + ε)·m]` contains a non-zero bit for large `m`
(`exists_nonzero_bit_in_interval_of_dyadicDio`): the 1-bit positions have
**bounded multiplicative gaps**.

## Application (hypotheses, not yet formalized)

- `μ(e - 2) = 2` (classical, from Euler's explicit continued fraction for
  `e`) would give `DyadicDio (e-2) 2 c`, hence non-zero bits of `e-2` in
  every interval `(m, (2+ε)m]` for large `m`.
- `μ(π) ≤ 7.11` (Salikhov 2008; Zeilberger–Zudilin 2020) would give the
  analogous statement for `π - 3` with intervals `(m, (7.11+ε)m]`.

## Barrier (why this cannot alone prove the spectrum infinite)

A finite prime spectrum means all 1-bit positions are `Q`-smooth for some
finite `Q`.  But smooth sets are *multiplicatively dense*: the powers of
`2` (if `2 ∈ Q`) have consecutive ratio exactly `2`, so the multiplicative
gap bound is consistent with `natSet ⊆ smooth(Q)`.  Closing the argument
requires the specific structure of the bits, not just their positions.
-/

namespace PrimeSpectrumDiophantine

open Real
open Filter
open HolarchicNatSet.Defs

/-! ## 1. Zero-runs give dyadic approximations -/

/-- A 0-bit at position `n ≥ 1` means the floor doubles exactly. -/
lemma floor_pow_eq_two_mul_floor_of_bitR_eq_zero {n : ℕ} (_hn : 0 < n) {x : ℝ}
    (h : bitR n x = 0) : ⌊(2 : ℝ) ^ n * x⌋ = 2 * ⌊(2 : ℝ) ^ (n - 1) * x⌋ := by
  unfold bitR at h
  linarith

/-- Iterating over a zero-run: if bits `m+1, ..., m+L` are all 0, then
    `⌊2^(m+L)·x⌋ = 2^L · ⌊2^m·x⌋`. -/
lemma floor_pow_add_eq_pow_mul_floor_of_zeroRun {m L : ℕ} {x : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ L → bitR (m + i) x = 0) :
    ⌊(2 : ℝ) ^ (m + L) * x⌋ = (2 : ℤ) ^ L * ⌊(2 : ℝ) ^ m * x⌋ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hbit : bitR (m + (L + 1)) x = 0 := h (L + 1) (by omega) (by omega)
    have hpos : 0 < m + (L + 1) := by omega
    have hstep := floor_pow_eq_two_mul_floor_of_bitR_eq_zero hpos hbit
    have hsub : m + (L + 1) - 1 = m + L := by omega
    rw [hsub] at hstep
    rw [hstep]
    rw [ih (fun i hi hiL => h i hi (by omega))]
    rw [pow_succ]
    ring

/-- **Zero-run ⇒ dyadic approximation** (floor form): with `a = ⌊2^m·x⌋`,
    `a ≤ 2^m·x` and `2^(m+L)·x < 2^L·a + 1`. -/
lemma zeroRun_dyadic_approx {x : ℝ} {m L : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ L → bitR (m + i) x = 0) :
    ∃ a : ℤ, (a : ℝ) ≤ (2 : ℝ) ^ m * x ∧ (2 : ℝ) ^ (m + L) * x < (a : ℝ) * (2 : ℝ) ^ L + 1 := by
  refine ⟨⌊(2 : ℝ) ^ m * x⌋, Int.floor_le _, ?_⟩
  have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ (m + L) * x)
  rw [floor_pow_add_eq_pow_mul_floor_of_zeroRun h] at hlt
  push_cast at hlt
  convert hlt using 1
  ring

/-- **Zero-run ⇒ dyadic approximation** (absolute-value form):
    `|x - a/2^m| < 2^-(m+L)`. -/
lemma zeroRun_abs_approx {x : ℝ} {m L : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ L → bitR (m + i) x = 0) :
    ∃ a : ℤ, |x - (a : ℝ) / (2 : ℝ) ^ m| < ((2 : ℝ) ^ (m + L))⁻¹ := by
  obtain ⟨a, hlo, hhi⟩ := zeroRun_dyadic_approx h
  refine ⟨a, abs_lt.mpr ⟨?_, ?_⟩⟩
  · -- -(2^(m+L))⁻¹ < x - a/2^m : the difference is ≥ 0
    have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
    have hdiv : (a : ℝ) / (2 : ℝ) ^ m ≤ x := (div_le_iff₀ hpos).mpr (by
      rw [mul_comm]; exact hlo)
    have hpos' : 0 < ((2 : ℝ) ^ (m + L))⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
    linarith
  · -- x - a/2^m < (2^(m+L))⁻¹  ⟺  (x - a/2^m)·2^(m+L) < 1
    rw [inv_eq_one_div, lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have hpow : (a : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ (m + L) = (a : ℝ) * (2 : ℝ) ^ L := by
      field_simp
      rw [pow_add]
      ring
    calc
      (x - (a : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m + L)
          = (2 : ℝ) ^ (m + L) * x - (a : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ (m + L) := by ring
      _ = (2 : ℝ) ^ (m + L) * x - (a : ℝ) * (2 : ℝ) ^ L := by rw [hpow]
      _ < 1 := by linarith

/-! ## 2. The dyadic Diophantine condition -/

/-- **Dyadic Diophantine condition** with exponent `μ₀` and constant `c`:
    every dyadic rational `a/2^m` stays at distance `≥ c·2^(-μ₀·m)` from `x`.
    This is the restriction of "irrationality measure `≤ μ₀`" to dyadic
    denominators — all the zero-run argument needs. -/
def DyadicDio (x : ℝ) (μ₀ c : ℝ) : Prop :=
  ∀ (a : ℤ) (m : ℕ), c * (2 : ℝ) ^ (-(μ₀ * (m : ℝ))) ≤ |x - (a : ℝ) / (2 : ℝ) ^ m|

/-! ## 3. The conditional multiplicative-gap theorem -/

/-- **Conditional multiplicative-gap theorem.** If `x` satisfies the dyadic
    Diophantine condition with exponent `μ₀ ≥ 1` and constant `c > 0`, then
    for every `ε > 0` there is `M` such that for all `m ≥ M`, every zero-run
    starting at `m` has length `L < (μ₀ - 1 + ε)·m`. -/
theorem zeroRun_length_bound_of_dyadicDio {x μ₀ c : ℝ} (_hμ : 1 ≤ μ₀) (hc : 0 < c)
    (hDio : DyadicDio x μ₀ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ L : ℕ,
      (∀ i, 1 ≤ i → i ≤ L → bitR (m + i) x = 0) → (L : ℝ) < (μ₀ - 1 + ε) * (m : ℝ) := by
  -- first: c·2^(εm) → ∞
  have h1 : Tendsto (fun m : ℕ => ε * (m : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop ⌈b / ε⌉₊] with m hm
    have hm' : (⌈b / ε⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : b / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) hm'
    exact (div_le_iff₀ hε).mp hdiv |>.trans_eq (by ring)
  have h2 : Tendsto (fun y : ℝ => (2 : ℝ) ^ y) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)
  have h3 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (ε * (m : ℝ))) atTop atTop := h2.comp h1
  have htend : Tendsto (fun m : ℕ => c * (2 : ℝ) ^ (ε * (m : ℝ))) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    have hev : ∀ᶠ m : ℕ in atTop, b / c ≤ (2 : ℝ) ^ (ε * (m : ℝ)) :=
      tendsto_atTop.1 h3 (b / c)
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine eventually_atTop.2 ⟨M, fun m hm => ?_⟩
    have hb : b / c ≤ (2 : ℝ) ^ (ε * (m : ℝ)) := hM m hm
    exact (div_le_iff₀ hc).mp hb |>.trans_eq (by ring)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ c * (2 : ℝ) ^ (ε * (M : ℝ)) :=
    (tendsto_atTop.1 htend 1).exists
  refine ⟨M, fun m hm L hzero => ?_⟩
  by_contra! hge
  -- hge : (μ₀ - 1 + ε) * (m : ℝ) ≤ (L : ℝ)
  obtain ⟨a, hlo, hhi⟩ := zeroRun_dyadic_approx hzero
  have hDio' := hDio a m
  have hposm : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hdiv : (a : ℝ) / (2 : ℝ) ^ m ≤ x := (div_le_iff₀ hposm).mpr (by
    rw [mul_comm]; exact hlo)
  have habs : |x - (a : ℝ) / (2 : ℝ) ^ m| = x - (a : ℝ) / (2 : ℝ) ^ m :=
    abs_of_nonneg (sub_nonneg.mpr hdiv)
  rw [habs] at hDio'
  have hposmL : 0 < (2 : ℝ) ^ (m + L) := pow_pos (by norm_num) _
  have hupper : x - (a : ℝ) / (2 : ℝ) ^ m < ((2 : ℝ) ^ (m + L))⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hposmL]
    have hpow : (a : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ (m + L) = (a : ℝ) * (2 : ℝ) ^ L := by
      field_simp
      rw [pow_add]
      ring
    calc
      (x - (a : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m + L)
          = (2 : ℝ) ^ (m + L) * x - (a : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ (m + L) := by ring
      _ = (2 : ℝ) ^ (m + L) * x - (a : ℝ) * (2 : ℝ) ^ L := by rw [hpow]
      _ < 1 := by linarith
  have hchain : c * (2 : ℝ) ^ (-(μ₀ * (m : ℝ))) < ((2 : ℝ) ^ (m + L))⁻¹ :=
    lt_of_le_of_lt hDio' hupper
  -- multiply by 2^(m+L) > 0 and simplify the rpow algebra
  have hmul := mul_lt_mul_of_pos_right hchain hposmL
  rw [inv_mul_cancel₀ (ne_of_gt hposmL)] at hmul
  have hconvert : (2 : ℝ) ^ (m + L) = (2 : ℝ) ^ ((m + L : ℕ) : ℝ) :=
    (Real.rpow_natCast (2 : ℝ) (m + L)).symm
  rw [hconvert] at hmul
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  have hsum : -(μ₀ * (m : ℝ)) + ((m + L : ℕ) : ℝ) = (m + L : ℝ) - μ₀ * (m : ℝ) := by
    push_cast
    ring
  rw [hsum] at hmul
  -- hmul : c * 2^((m+L) - μ₀·m) < 1
  have hexp_ge : ε * (M : ℝ) ≤ (m + L : ℝ) - μ₀ * (m : ℝ) := by
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hpow_ge : (2 : ℝ) ^ (ε * (M : ℝ)) ≤ (2 : ℝ) ^ ((m + L : ℝ) - μ₀ * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hcontra : 1 ≤ c * (2 : ℝ) ^ ((m + L : ℝ) - μ₀ * (m : ℝ)) :=
    calc
      1 ≤ c * (2 : ℝ) ^ (ε * (M : ℝ)) := hM
      _ ≤ c * (2 : ℝ) ^ ((m + L : ℝ) - μ₀ * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hc)
  linarith

/-- For `n ≥ 1`, `bitR n x` is always 0 or 1 (any real `x`). -/
lemma bitR_mem_zero_one {x : ℝ} {n : ℕ} (hn : 0 < n) : bitR n x = 0 ∨ bitR n x = 1 := by
  rw [bitR_eq_floor_two_fract hn x]
  set y := 2 * Int.fract ((2 : ℝ) ^ (n - 1) * x) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hy1 : y < 2 := by
    rw [hy]
    linarith [Int.fract_lt_one ((2 : ℝ) ^ (n - 1) * x)]
  have hlo : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hhi : ⌊y⌋ < 2 := by
    have h : (⌊y⌋ : ℝ) < 2 := lt_of_le_of_lt (Int.floor_le y) hy1
    exact mod_cast h
  omega

/-- **Contrapositive form:** under the dyadic Diophantine condition with
    exponent `μ₀ ≥ 1`, for every `ε > 0` there is `M` such that for all
    `m ≥ M` the interval `(m, (μ₀+ε)·m]` contains a position `n` with
    `bitR n x ≠ 0` (a 1-bit, by `bitR_mem_zero_one`). -/
theorem exists_nonzero_bit_in_interval_of_dyadicDio {x μ₀ c : ℝ} (hμ : 1 ≤ μ₀) (hc : 0 < c)
    (hDio : DyadicDio x μ₀ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ n : ℕ, m < n ∧ (n : ℝ) ≤ (μ₀ + ε) * (m : ℝ) ∧ bitR n x ≠ 0 := by
  set ε' := ε / 2 with hε'
  have hε'pos : 0 < ε' := half_pos hε
  obtain ⟨M₁, hM₁⟩ := zeroRun_length_bound_of_dyadicDio hμ hc hDio hε'pos
  set M₂ := ⌈2 / ε⌉₊ with hM₂
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  have hm₁ : M₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm₂ : M₂ ≤ m := le_trans (le_max_right _ _) hm
  by_contra! hcon
  -- hcon : ∀ n, m < n → (n : ℝ) ≤ (μ₀ + ε) * m → bitR n x = 0
  set L := ⌈(μ₀ - 1 + ε') * (m : ℝ)⌉₊ with hL
  have hnonneg : 0 ≤ (μ₀ - 1 + ε') * (m : ℝ) :=
    mul_nonneg (by linarith) (by positivity)
  have hL_ge : (μ₀ - 1 + ε') * (m : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_le : (L : ℝ) < (μ₀ - 1 + ε') * (m : ℝ) + 1 := Nat.ceil_lt_add_one hnonneg
  have hzero : ∀ i, 1 ≤ i → i ≤ L → bitR (m + i) x = 0 := by
    intro i hi hiL
    apply hcon (m + i) (by omega)
    have hiL' : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast hiL
    have hm2 : 2 ≤ ε * (m : ℝ) := by
      have hceil : (2 : ℝ) / ε ≤ (M₂ : ℝ) := Nat.le_ceil _
      have hM₂m : (M₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₂
      exact (div_le_iff₀ hε).mp (le_trans hceil hM₂m) |>.trans_eq (by ring)
    push_cast
    nlinarith
  have hbound := hM₁ m hm₁ L hzero
  -- hbound : (L : ℝ) < (μ₀ - 1 + ε') * m, contradicting hL_ge
  linarith

end PrimeSpectrumDiophantine
