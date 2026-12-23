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
# Prime Multiples Hypothesis: Batch Verification (100 primes, p = 509..1627)

Lean-verified: for 100 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.

Max N = 1652. Entries split into groups by N range for manageable `native_decide` calls.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch2

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (521, 1, 524),
    (541, 1, 544),
    (547, 1, 552),
    (557, 1, 560),
    (563, 1, 568),
    (593, 1, 598),
    (617, 1, 624),
    (619, 1, 624),
    (631, 1, 638),
    (641, 1, 644),
    (653, 1, 656),
    (661, 1, 666),
    (673, 1, 678),
    (677, 1, 682),
    (691, 1, 696),
    (743, 1, 750),
    (751, 1, 758),
    (757, 1, 764),
    (761, 1, 768),
    (769, 1, 772),
    (773, 1, 776),
    (787, 1, 792),
    (797, 1, 800)
  ]

def pmhData_b : List (ℕ × ℕ × ℕ) :=
  [
    (523, 2, 1050),
    (569, 2, 1144),
    (577, 2, 1158),
    (809, 1, 816),
    (811, 1, 816),
    (829, 1, 832),
    (839, 1, 844),
    (857, 1, 864),
    (881, 1, 888),
    (907, 1, 912),
    (911, 1, 916),
    (937, 1, 944),
    (941, 1, 948),
    (947, 1, 954),
    (953, 1, 960),
    (971, 1, 976),
    (977, 1, 984),
    (983, 1, 992),
    (991, 1, 998),
    (997, 1, 1004),
    (1009, 1, 1016),
    (1013, 1, 1022),
    (1039, 1, 1042),
    (1051, 1, 1056),
    (1061, 1, 1064),
    (1063, 1, 1068),
    (1087, 1, 1090),
    (1091, 1, 1096),
    (1097, 1, 1102),
    (1103, 1, 1108),
    (1109, 1, 1114),
    (1117, 1, 1120),
    (1163, 1, 1168),
    (1181, 1, 1184),
    (1187, 1, 1192),
    (1193, 1, 1200)
  ]

def pmhData_c : List (ℕ × ℕ × ℕ) :=
  [
    (509, 3, 1536),
    (599, 2, 1204),
    (613, 2, 1232),
    (643, 2, 1290),
    (647, 2, 1298),
    (709, 2, 1424),
    (719, 2, 1444),
    (739, 2, 1484),
    (823, 2, 1652),
    (1217, 1, 1222),
    (1229, 1, 1234),
    (1231, 1, 1236),
    (1249, 1, 1256),
    (1283, 1, 1288),
    (1297, 1, 1302),
    (1301, 1, 1306),
    (1303, 1, 1308),
    (1307, 1, 1312),
    (1361, 1, 1368),
    (1367, 1, 1374),
    (1399, 1, 1408),
    (1459, 1, 1466),
    (1471, 1, 1476),
    (1481, 1, 1488),
    (1487, 1, 1494),
    (1489, 1, 1496),
    (1493, 1, 1500),
    (1499, 1, 1504),
    (1511, 1, 1520),
    (1531, 1, 1536),
    (1549, 1, 1552),
    (1567, 1, 1572),
    (1571, 1, 1576),
    (1583, 1, 1588),
    (1597, 1, 1600),
    (1607, 1, 1612),
    (1609, 1, 1616),
    (1613, 1, 1618),
    (1619, 1, 1624),
    (1621, 1, 1628),
    (1627, 1, 1632)
  ]

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 23 prime bit computations (N up to 800)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_a : pmhData_a.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 36 prime bit computations (N up to 1200)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_b : pmhData_b.all pmhEntryValid := by
  native_decide

set_option maxHeartbeats 40000000 in
-- Increased heartbeat limit for Lean verification of 41 prime bit computations (N up to 1652)
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_c : pmhData_c.all pmhEntryValid := by
  native_decide

def pmhDataAll : List (ℕ × ℕ × ℕ) :=
  pmhData_a ++ pmhData_b ++ pmhData_c

theorem pmh_all_verified : pmhDataAll.all pmhEntryValid := by
  unfold pmhDataAll
  simp only [List.all_append]
  simp [pmh_all_verified_a, pmh_all_verified_b, pmh_all_verified_c]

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

end PrimeMultiplesBatch2
