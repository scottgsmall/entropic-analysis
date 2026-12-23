/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Batch 6 (88 primes, p = 727..3923)

Lean-verified: for 88 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.  All verification logic lives in `PrimeMultiplesCommon`;
this file contains only witness data and `native_decide` checks.

Max N = 7856. Entries are grouped by size; each group is one `native_decide` call.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch6

open HolarchicNatSet.Defs
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (727, 7, 5096),
    (821, 5, 4108),
    (1019, 6, 6124),
    (1033, 6, 6204),
    (1049, 5, 5248),
    (1123, 5, 5624),
    (1151, 6, 6912),
    (1259, 5, 6302),
    (1289, 5, 6452),
    (1321, 4, 5290),
    (1423, 4, 5696),
    (1439, 3, 4322),
    (1447, 4, 5794),
    (1453, 3, 4364),
    (1601, 3, 4808),
    (1723, 4, 6900),
    (1733, 3, 5204),
    (1753, 3, 5264),
    (1759, 3, 5282),
    (1861, 4, 7452),
    (1873, 4, 7500),
    (1913, 3, 5746),
    (1931, 4, 7732),
    (2003, 2, 4016),
    (2039, 2, 4088),
    (2053, 2, 4110),
    (2081, 2, 4166),
    (2083, 2, 4170),
    (2111, 3, 6338),
    (2129, 2, 4264),
    (2213, 2, 4432),
    (2237, 2, 4480),
    (2269, 2, 4544),
    (2273, 3, 6826),
    (2281, 2, 4568),
    (2309, 2, 4624),
    (2311, 2, 4626),
    (2341, 3, 7032),
    (2351, 3, 7060),
    (2371, 3, 7120),
    (2381, 2, 4768),
    (2383, 2, 4772),
    (2393, 3, 7184),
    (2411, 2, 4830),
    (2417, 2, 4840),
    (2437, 2, 4880),
    (2467, 3, 7408),
    (2477, 3, 7438),
    (2617, 2, 5240),
    (2621, 2, 5248),
    (2657, 2, 5320),
    (2663, 2, 5332),
    (2741, 2, 5488),
    (2791, 2, 5590),
    (2857, 2, 5720),
    (2861, 2, 5728),
    (2897, 2, 5800),
    (2903, 2, 5814),
    (2939, 2, 5888),
    (2963, 2, 5934)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 60 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_a : pmhData_a.all pmhEntryValid := by
  native_decide

def pmhData_b : List (ℕ × ℕ × ℕ) :=
  [
    (2969, 2, 5946),
    (3037, 2, 6080),
    (3049, 2, 6108),
    (3119, 2, 6244),
    (3167, 2, 6340),
    (3187, 2, 6382),
    (3191, 2, 6390),
    (3203, 2, 6412),
    (3217, 2, 6440),
    (3253, 2, 6512),
    (3433, 2, 6874),
    (3467, 2, 6942),
    (3533, 2, 7072),
    (3583, 2, 7170),
    (3593, 2, 7192),
    (3613, 2, 7232),
    (3637, 2, 7280),
    (3677, 2, 7360),
    (3697, 2, 7402),
    (3709, 2, 7424),
    (3821, 2, 7650),
    (3853, 2, 7712),
    (3877, 2, 7760),
    (3881, 2, 7770),
    (3889, 2, 7786),
    (3907, 2, 7822),
    (3919, 2, 7846),
    (3923, 2, 7856)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 28 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_b : pmhData_b.all pmhEntryValid := by
  native_decide


def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_a ++ pmhData_b

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid := by
  unfold pmhDataAll
  simp only [List.all_append]
  simp [pmh_all_verified_a, pmh_all_verified_b]

/-- For each entry, the (k*p)-th bit of the actual e-2 equals 1. -/
theorem pmh_bit_verified (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    bitR (k * p) (Real.exp 1 - 2) = 1 :=
  pmh_bit_of_mem pmh_all_verified h

/-- For each entry, p lies in the prime spectrum of e-2. -/
theorem pmh_verified_primes (p k N : ℕ) (h : (p, k, N) ∈ pmhDataAll) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 :=
  pmh_spectrum_of_mem pmh_all_verified h

def verifiedPrimes : List ℕ :=
  pmhDataAll.map (fun (p, _, _) => p)

#eval verifiedPrimes.length

end PrimeMultiplesBatch6
