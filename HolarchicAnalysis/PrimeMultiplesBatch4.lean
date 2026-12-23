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
# Prime Multiples Hypothesis: Batch Verification (30 primes, p = 733..2549)

Lean-verified: for 30 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.

Max N = 2558. Entries split into groups by N range for manageable `native_decide` calls.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch4

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability
open PrimeMultiplesCommon

def pmhData_d : List (ℕ × ℕ × ℕ) :=
  [
    (733, 3, 2204),
    (1129, 2, 2264),
    (1153, 2, 2310),
    (1213, 2, 2432),
    (1237, 2, 2480),
    (2203, 1, 2208),
    (2207, 1, 2212),
    (2221, 1, 2226),
    (2239, 1, 2244),
    (2243, 1, 2248),
    (2251, 1, 2256),
    (2267, 1, 2272),
    (2287, 1, 2294),
    (2293, 1, 2300),
    (2297, 1, 2304),
    (2333, 1, 2336),
    (2339, 1, 2344),
    (2377, 1, 2384),
    (2399, 1, 2404),
    (2423, 1, 2432),
    (2441, 1, 2448),
    (2447, 1, 2452),
    (2459, 1, 2464),
    (2473, 1, 2480)
  ]

def pmhData_e : List (ℕ × ℕ × ℕ) :=
  [
    (2503, 1, 2510),
    (2521, 1, 2528),
    (2531, 1, 2538),
    (2539, 1, 2546),
    (2543, 1, 2552),
    (2549, 1, 2558)
  ]

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 24 prime bit computations (N up to 2480)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_d : pmhData_d.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 6 prime bit computations (N up to 2558)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_e : pmhData_e.all pmhEntryValid := by
  native_decide

def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_d ++ pmhData_e

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid := by
  unfold pmhDataAll
  simp only [List.all_append]
  simp [pmh_all_verified_d, pmh_all_verified_e]

/-- For each entry, the (k*p)-th bit of the actual e-2 equals 1.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_bit_of_mem`. -/
theorem pmh_bit_verified (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    bitR (k * p) (Real.exp 1 - 2) = 1 :=
  pmh_bit_of_mem pmh_all_verified h

/-- For each entry, p lies in the prime spectrum of e-2.
    Delegates to the shared subroutine `PrimeMultiplesCommon.pmh_spectrum_of_mem`. -/
theorem pmh_verified_primes (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 :=
  pmh_spectrum_of_mem pmh_all_verified h

def verifiedPrimes : List ℕ :=
  pmhDataAll.map (fun (p, _, _) => p)

#eval verifiedPrimes.length

end PrimeMultiplesBatch4
