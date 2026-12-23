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
# Prime Multiples Hypothesis: Batch Verification (50 primes, p = 503..2179)

Lean-verified: for 50 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.

Max N = 2184. Entries split into groups by N range for manageable `native_decide` calls.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch3

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability
open PrimeMultiplesCommon

def pmhData_c : List (ℕ × ℕ × ℕ) :=
  [
    (827, 2, 1662),
    (1657, 1, 1664),
    (1667, 1, 1672),
    (1669, 1, 1674)
  ]

def pmhData_d : List (ℕ × ℕ × ℕ) :=
  [
    (503, 4, 2020),
    (571, 3, 1720),
    (587, 3, 1768),
    (607, 3, 1826),
    (683, 3, 2052),
    (863, 2, 1732),
    (883, 2, 1774),
    (967, 2, 1940),
    (1021, 2, 2048),
    (1697, 1, 1704),
    (1699, 1, 1704),
    (1709, 1, 1716),
    (1741, 1, 1748),
    (1783, 1, 1792),
    (1789, 1, 1792),
    (1801, 1, 1808),
    (1811, 1, 1816),
    (1823, 1, 1828),
    (1831, 1, 1838),
    (1847, 1, 1856),
    (1867, 1, 1872),
    (1877, 1, 1884),
    (1889, 1, 1896),
    (1901, 1, 1908),
    (1907, 1, 1916),
    (1949, 1, 1956),
    (1973, 1, 1982),
    (1979, 1, 1984),
    (1987, 1, 1994),
    (1993, 1, 2000),
    (1999, 1, 2008),
    (2011, 1, 2018),
    (2017, 1, 2024),
    (2027, 1, 2036),
    (2069, 1, 2072),
    (2087, 1, 2092),
    (2089, 1, 2094),
    (2099, 1, 2104),
    (2113, 1, 2116),
    (2131, 1, 2136),
    (2137, 1, 2144),
    (2141, 1, 2144),
    (2143, 1, 2148),
    (2153, 1, 2160),
    (2161, 1, 2168),
    (2179, 1, 2184)
  ]

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 4 prime bit computations (N up to 1674)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_c : pmhData_c.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 46 prime bit computations (N up to 2184)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_d : pmhData_d.all pmhEntryValid := by
  native_decide

def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_c ++ pmhData_d

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid := by
  unfold pmhDataAll
  simp only [List.all_append]
  simp [pmh_all_verified_c, pmh_all_verified_d]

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

end PrimeMultiplesBatch3
