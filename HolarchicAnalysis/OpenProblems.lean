/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.HolarchicNatSetTheory

/-!
# Explicit open problems

This opt-in module contains the repository's only two `axiom` declarations and
the capstones that depend on them. The default `HolarchicAnalysis` root and
`HolarchicNatSetTheory` do not import this module. Conditional reductions stay
in the unconditional theory module.
-/

set_option linter.style.longLine false

namespace HolarchicNatSet

namespace Theory

open HolarchicNatSet.Defs

/-- `countUpTo S` is monotone in `N`. (Provable.) -/
private lemma countUpTo_monotone {S : Set ℕ} {M N : ℕ} (h : M ≤ N) :
    countUpTo S M ≤ countUpTo S N := by
  classical
  rw [countUpTo, countUpTo]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

open Classical in
axiom piNatSet_superpolynomial : ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
    (Nat.log 2 N + 1) ^ k < countUpTo piNatSet N

/-- The 1-bit positions of π−3 have infinitely many distinct prime divisors.
    Follows from `piNatSet_superpolynomial` via the P-smooth counting bound. -/
theorem piNatSetPrimeDivisorsInfinite :
    (piNatSetPrimeDivisors : Set ℕ).Infinite :=
  infinite_primeDivisors_of_superpolynomial piNatSet_superpolynomial

/-- **CORE OPEN LEMMA (Direction 1).**  The partial sum Σ_{n=2}^N 1/n! = A/N!
    (with A = Σ_{n=2}^N N!/n! ∈ ℕ) has at least c·N ones among its first v₂(N!)
    binary digits, for some absolute constant c > 0 and all large N.
    This is the hard analytic step: it requires showing that carries in the
    factorial series, summed in base 2, leave a positive linear density of 1s.

    Status: the unconditional facts `eNatSet_infinite` /
    `eNatSetZeros_infinite` give infinitely many 1s and 0s; the positive
    linear *density* asserted here
    remains open (it would follow from binary normality of e). -/
axiom factorial_partial_sum_linear_ones :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)

/-- From the core lemma, `eNatSet_superpolynomial` follows: v₂(N!) ≥ N − log₂ N − 1,
    so for large N, countUpTo eNatSet N ≥ countUpTo eNatSet (v₂(N!)) ≥ c·N,
    and c·N eventually exceeds (log₂ N + 1)^k for any fixed k. -/
theorem eNatSet_superpolynomial_of_factorial :
    ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo eNatSet N := by
  obtain ⟨c, hc, _hN⟩ := factorial_partial_sum_linear_ones
  intro k
  rw [Filter.eventually_atTop] at _hN ⊢
  obtain ⟨N₀, hN₀⟩ := _hN
  have h_asymp := eventually_polylog_lt_linear k c hc
  rw [Filter.eventually_atTop] at h_asymp
  obtain ⟨N₁, hN₁⟩ := h_asymp
  set N₂ := max N₀ N₁ with hN₂
  refine ⟨N₂, fun N _hN => ?_⟩
  have hN₀_le : N₀ ≤ N := le_trans (le_max_left _ _) _hN
  have hN₁_le : N₁ ≤ N := le_trans (le_max_right _ _) _hN
  have h_core : c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
      := hN₀ N hN₀_le
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h_v2_le_N : padicValNat 2 (Nat.factorial N) ≤ N := padicValNat_factorial_le (p := 2) N
  have h_count_mono : countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) ≤ countUpTo eNatSet N :=
    countUpTo_monotone h_v2_le_N
  have h_cN_le : c * (N : ℝ) ≤ (countUpTo eNatSet N : ℝ) := by
    have h_cast : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
        ≤ (countUpTo eNatSet N : ℝ) := by
      exact mod_cast h_count_mono
    linarith
  have h_polylog : ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) < c * (N : ℝ) := hN₁ N hN₁_le
  have h_goal_real : ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) < (countUpTo eNatSet N : ℝ) := by linarith
  exact mod_cast h_goal_real

/-- The 1-bit positions of e−2 have infinitely many distinct prime divisors.
    Follows from `eNatSet_superpolynomial_of_factorial` (which uses the core
    `factorial_partial_sum_linear_ones` axiom) via the P-smooth counting bound. -/
theorem eNatSetPrimeDivisorsInfinite :
    (eNatSetPrimeDivisors : Set ℕ).Infinite :=
  infinite_primeDivisors_of_superpolynomial eNatSet_superpolynomial_of_factorial

end Theory

end HolarchicNatSet
