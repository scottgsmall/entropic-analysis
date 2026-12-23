/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Large 4 (mistral-large-4-0), Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.PrimeSpectrumStability
import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Verified for 45 Primes

Lean-verified: for 45 primes p ≤ 229, there exists n = k*p such that
bitR n (e-2) = 1. This is the Prime Multiples Hypothesis (PMH) for these primes.
-/

set_option linter.style.emptyLine false

namespace PrimeMultiplesVerification

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability
open PrimeMultiplesCommon

def pmhData : List (ℕ × ℕ × ℕ) :=
  [ (2, 2, 6), (3, 1, 4), (5, 2, 12), (7, 1, 8), (11, 1, 14),
    (13, 2, 30), (17, 3, 56), (19, 4, 80), (23, 2, 48), (29, 2, 64),
    (31, 1, 32), (37, 1, 40), (41, 1, 44), (43, 1, 48), (47, 4, 192),
    (53, 1, 56), (59, 1, 64), (61, 1, 64), (67, 1, 70), (71, 1, 74),
    (73, 4, 296), (79, 2, 160), (83, 3, 256), (89, 1, 94), (97, 1, 100),
    (101, 1, 104), (103, 2, 210), (107, 1, 112), (113, 1, 118), (127, 1, 128),
    (131, 1, 134), (137, 1, 140), (139, 1, 144), (149, 2, 304), (151, 1, 156),
    (157, 1, 160), (163, 1, 168), (167, 2, 338), (179, 2, 364), (181, 1, 186),
    (191, 1, 194), (193, 1, 196), (199, 1, 204), (227, 2, 460), (229, 2, 464) ]

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for Lean verification of 45 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of 45 prime bit verifications
theorem pmh_all_verified : pmhData.all pmhEntryValid := by
  native_decide

/-! ## Lift to actual e-2 bits -/

/-- For each entry, the (k*p)-th bit of the actual e-2 equals 1.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_bit_of_mem`. -/
theorem pmh_bit_verified (p k N : ℕ) (h : (p, k, N) ∈ pmhData) :
    bitR (k * p) (Real.exp 1 - 2) = 1 :=
  pmh_bit_of_mem pmh_all_verified h

/-! ## PMH for the verified primes -/

/-- For each entry, p lies in the prime spectrum of e-2.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_spectrum_of_mem`. -/
theorem pmh_verified_primes (p k N : ℕ) (h : (p, k, N) ∈ pmhData) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 :=
  pmh_spectrum_of_mem pmh_all_verified h

/-! ## Connection to infinite prime spectrum -/

private lemma bitR_zero_eq_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    bitR 0 x = 0 := by
  rcases hx with ⟨hx0, hx1⟩
  dsimp [bitR]
  norm_num
  have hfloor : ⌊x⌋ = (0 : ℤ) := by
    apply le_antisymm
    · have h : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have h' : (⌊x⌋ : ℝ) < 1 := by linarith
      by_contra! hge
      have : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hge
      linarith
    · simpa using Int.floor_mono hx0
  rw [hfloor]
  simp

theorem infinite_spectrum_of_pmh
    (hPMH : ∀ p, Nat.Prime p → ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1) :
    (primeDivisors eNatSet).Infinite := by
  rw [infinite_primeDivisors_iff_not_subset_smooth]
  intro Q hQfin hsub
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ Q, q ≤ M := by
    have := Set.Finite.bddAbove hQfin
    obtain ⟨M, hM⟩ := this
    refine ⟨M, fun q hq => hM hq⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hp_gt_M : M < p := by omega
  have hp_notin_Q : p ∉ Q := by
    intro hpQ; have := hM p hpQ; omega
  obtain ⟨n, hp_dvd_n, hn_bit⟩ := hPMH p hp_prime
  have hn_pos : 0 < n := by
    by_contra! hle
    have hn0 : n = 0 := by omega
    subst hn0
    have hmem : Real.exp 1 - 2 ∈ Set.Ico (0 : ℝ) 1 := by
      have hlow : (0 : ℝ) ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
      have hhigh : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
      exact ⟨hlow, hhigh⟩
    have hbit0 : bitR 0 (Real.exp 1 - 2) = 0 :=
      bitR_zero_eq_zero_of_mem_Ico hmem
    rw [hbit0] at hn_bit
    omega
  have hn_mem : n ∈ eNatSet := by
    dsimp [eNatSet]
    exact ⟨hn_pos, hn_bit⟩
  have hn_not_smooth : n ∉ smoothNumbers Q := by
    dsimp [smoothNumbers]
    push Not
    refine ⟨p, hp_prime, hp_dvd_n, hp_notin_Q⟩
  exact hn_not_smooth (hsub hn_mem)

end PrimeMultiplesVerification
