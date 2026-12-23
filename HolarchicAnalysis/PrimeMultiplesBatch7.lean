/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Batch 7 (33 primes, p = 1373..3943)

Lean-verified: for 33 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.  All verification logic lives in `PrimeMultiplesCommon`;
this file contains only witness data and `native_decide` checks.

Max N = 11952. Entries are grouped by size; each group is one `native_decide` call.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch7

open HolarchicNatSet.Defs
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (1373, 8, 10992),
    (1483, 7, 10386),
    (1663, 5, 8320),
    (2029, 4, 8128),
    (2063, 5, 10320),
    (2357, 4, 9436),
    (2389, 5, 11952),
    (2591, 4, 10368),
    (2687, 4, 10752),
    (2689, 3, 8076),
    (2693, 3, 8088),
    (2713, 4, 10860),
    (2729, 3, 8192),
    (2731, 3, 8196),
    (2801, 3, 8408),
    (2837, 3, 8516),
    (2879, 3, 8642),
    (2927, 4, 11716),
    (2971, 4, 11892),
    (3229, 3, 9696),
    (3307, 3, 9928),
    (3343, 3, 10036),
    (3461, 3, 10388),
    (3511, 3, 10540),
    (3517, 3, 10560),
    (3527, 3, 10588),
    (3541, 3, 10628),
    (3607, 3, 10828),
    (3631, 3, 10900),
    (3733, 3, 11208),
    (3769, 3, 11312),
    (3797, 3, 11396),
    (3943, 3, 11838)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 33 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_a : pmhData_a.all pmhEntryValid := by
  native_decide


def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_a

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid :=
  pmh_all_verified_a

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

end PrimeMultiplesBatch7
