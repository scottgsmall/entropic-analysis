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
# Prime Multiples Hypothesis: Extended Verification (95 primes, p ≤ 499)

Lean-verified: for 95 primes p ≤ 499, there exists n = k*p such that
bitR n (e-2) = 1. This extends `PrimeMultiplesVerification` (45 primes)
to all primes up to 499.

The verification uses the integer condition:
  k*p ≤ v₂(N!)  ∧  ((A_N * 2^(k*p)) / N!) % 2 = 1
which by `floor_two_pow_eMinusTwo_sub_partialSum_eq_zero` implies
bit (k*p) of e-2 = bit (k*p) of A_N/N! = 1.

Entries are split into groups by N range for manageable `native_decide` calls.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesExtended

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability
open PrimeMultiplesCommon

def pmhData_small : List (ℕ × ℕ × ℕ) :=
  [
    (2, 2, 6),
    (3, 1, 4),
    (5, 2, 12),
    (7, 1, 8),
    (11, 1, 14),
    (13, 2, 30),
    (17, 3, 56),
    (19, 4, 80),
    (23, 2, 48),
    (29, 2, 64),
    (31, 1, 32),
    (37, 1, 40),
    (41, 1, 44),
    (43, 1, 48),
    (47, 4, 192),
    (53, 1, 56),
    (59, 1, 64),
    (61, 1, 64),
    (67, 1, 70),
    (71, 1, 74),
    (73, 4, 296),
    (79, 2, 160),
    (83, 3, 256),
    (89, 1, 94),
    (97, 1, 100),
    (101, 1, 104),
    (103, 2, 210),
    (107, 1, 112),
    (113, 1, 118),
    (127, 1, 128),
    (131, 1, 134),
    (137, 1, 140),
    (139, 1, 144),
    (149, 2, 304),
    (151, 1, 156),
    (157, 1, 160),
    (163, 1, 168),
    (167, 2, 338),
    (179, 2, 364),
    (181, 1, 186),
    (191, 1, 194),
    (193, 1, 196),
    (199, 1, 204),
    (227, 2, 460),
    (229, 2, 464),
    (233, 1, 240),
    (239, 2, 484),
    (241, 1, 248),
    (251, 1, 256),
    (263, 1, 266),
    (269, 1, 272),
    (271, 1, 274),
    (283, 1, 288),
    (307, 1, 312),
    (311, 1, 316),
    (313, 1, 320),
    (331, 1, 336),
    (337, 1, 342),
    (349, 1, 352),
    (353, 1, 358),
    (379, 1, 384),
    (383, 1, 386),
    (389, 1, 392),
    (401, 1, 406),
    (419, 1, 424),
    (421, 1, 426),
    (433, 1, 440),
    (443, 1, 448),
    (461, 1, 466),
    (467, 1, 472),
    (479, 1, 484),
    (487, 1, 494),
    (491, 1, 496)
  ]

def pmhData_medium : List (ℕ × ℕ × ℕ) :=
  [
    (109, 6, 658),
    (173, 5, 872),
    (211, 3, 640),
    (223, 3, 672),
    (293, 3, 886),
    (317, 2, 640),
    (347, 2, 700),
    (359, 2, 724),
    (397, 2, 800),
    (431, 2, 868),
    (439, 2, 884),
    (449, 2, 904),
    (463, 2, 932)
  ]

def pmhData_large : List (ℕ × ℕ × ℕ) :=
  [
    (197, 6, 1186),
    (257, 5, 1288),
    (277, 5, 1392),
    (367, 3, 1104),
    (373, 4, 1500),
    (499, 2, 1006)
  ]

def pmhData_xlarge : List (ℕ × ℕ × ℕ) :=
  [
    (281, 8, 2254),
    (409, 4, 1642),
    (457, 5, 2292)
  ]

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for Lean verification of 73 prime bit computations (N up to 496)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_small : pmhData_small.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for Lean verification of 13 prime bit computations (N up to 932)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_medium : pmhData_medium.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for Lean verification of 6 prime bit computations (N up to 1500)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_large : pmhData_large.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 8000000 in
-- Increased heartbeat limit for Lean verification of 3 prime bit computations (N up to 2292)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_xlarge : pmhData_xlarge.all pmhEntryValid := by
  native_decide

def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_small ++ pmhData_medium ++ pmhData_large ++ pmhData_xlarge

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid := by
  unfold pmhDataAll
  simp only [List.all_append]
  simp [pmh_all_verified_small, pmh_all_verified_medium, pmh_all_verified_large, pmh_all_verified_xlarge]

/-! ## Lift to actual e-2 bits -/

/-- For each entry, the (k*p)-th bit of the actual e-2 equals 1.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_bit_of_mem`. -/
theorem pmh_bit_verified (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    bitR (k * p) (Real.exp 1 - 2) = 1 :=
  pmh_bit_of_mem pmh_all_verified h

/-! ## PMH for the verified primes -/

/-- For each entry, p lies in the prime spectrum of e-2.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_spectrum_of_mem`. -/
theorem pmh_verified_primes (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 :=
  pmh_spectrum_of_mem pmh_all_verified h

/-! ## Summary -/

/-- The list of all verified primes (p ≤ 499). -/
def verifiedPrimes : List ℕ :=
  pmhDataAll.map (fun (p, _, _) => p)

#eval verifiedPrimes.length

end PrimeMultiplesExtended
