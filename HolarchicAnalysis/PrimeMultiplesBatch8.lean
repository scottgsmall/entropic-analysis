/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Batch 8 (17 primes, p = 2347..3967)

Lean-verified: for 17 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.  All verification logic lives in `PrimeMultiplesCommon`;
this file contains only witness data and `native_decide` checks.

Max N = 15874. Entries are grouped by size; each group is one `native_decide` call.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch8

open HolarchicNatSet.Defs
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (2347, 6, 14088),
    (2711, 5, 13564),
    (2753, 5, 13774),
    (3019, 4, 12084),
    (3067, 5, 15344),
    (3079, 4, 12320),
    (3089, 4, 12360),
    (3169, 5, 15856),
    (3271, 4, 13090),
    (3359, 4, 13440),
    (3407, 4, 13634),
    (3449, 4, 13806),
    (3547, 4, 14198),
    (3623, 4, 14498),
    (3851, 4, 15412),
    (3863, 4, 15460),
    (3967, 4, 15874)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 17 prime bit computations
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

end PrimeMultiplesBatch8
