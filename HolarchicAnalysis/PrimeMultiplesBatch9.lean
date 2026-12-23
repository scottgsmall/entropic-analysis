/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Batch 9 (4 primes, p = 2633..3989)

Lean-verified: for 4 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.  All verification logic lives in `PrimeMultiplesCommon`;
this file contains only witness data and `native_decide` checks.

Max N = 23704. Entries are grouped by size; each group is one `native_decide` call.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch9

open HolarchicNatSet.Defs
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (2633, 9, 23704),
    (3413, 6, 20480),
    (3491, 6, 20954),
    (3989, 5, 19954)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 4 prime bit computations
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

end PrimeMultiplesBatch9
