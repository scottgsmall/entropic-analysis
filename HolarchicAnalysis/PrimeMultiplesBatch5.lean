/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import HolarchicAnalysis.PrimeMultiplesCommon

/-!
# Prime Multiples Hypothesis: Batch 5 (133 primes, p = 601..3947)

Lean-verified: for 133 additional primes, there exists n = k*p such that
bitR n (e-2) = 1.  All verification logic lives in `PrimeMultiplesCommon`;
this file contains only witness data and `native_decide` checks.

Max N = 4000. Entries are grouped by size; each group is one `native_decide` call.
-/

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace PrimeMultiplesBatch5

open HolarchicNatSet.Defs
open PrimeMultiplesCommon

def pmhData_a : List (ℕ × ℕ × ℕ) :=
  [
    (601, 5, 3012),
    (659, 4, 2640),
    (701, 4, 2812),
    (853, 3, 2562),
    (859, 3, 2582),
    (877, 3, 2636),
    (887, 3, 2668),
    (919, 3, 2764),
    (929, 3, 2794),
    (1031, 3, 3098),
    (1069, 3, 3212),
    (1093, 3, 3286),
    (1171, 3, 3520),
    (1201, 3, 3608),
    (1223, 3, 3676),
    (1277, 2, 2560),
    (1279, 3, 3842),
    (1291, 2, 2588),
    (1319, 2, 2644),
    (1327, 2, 2660),
    (1381, 2, 2768),
    (1409, 2, 2824),
    (1427, 2, 2860),
    (1429, 2, 2864),
    (1433, 2, 2872),
    (1451, 2, 2910),
    (1523, 2, 3056),
    (1543, 2, 3090),
    (1553, 2, 3112),
    (1559, 2, 3124),
    (1579, 2, 3164),
    (1637, 2, 3280),
    (1693, 2, 3392),
    (1721, 2, 3450),
    (1747, 2, 3502),
    (1777, 2, 3562),
    (1787, 2, 3584),
    (1871, 2, 3748),
    (1879, 2, 3766),
    (1933, 2, 3872),
    (1951, 2, 3908),
    (1997, 2, 4000),
    (2551, 1, 2560),
    (2557, 1, 2560),
    (2579, 1, 2584),
    (2593, 1, 2598),
    (2609, 1, 2616),
    (2647, 1, 2654),
    (2659, 1, 2664),
    (2671, 1, 2678),
    (2677, 1, 2684),
    (2683, 1, 2688),
    (2699, 1, 2704),
    (2707, 1, 2712),
    (2719, 1, 2724),
    (2749, 1, 2754),
    (2767, 1, 2774),
    (2777, 1, 2784),
    (2789, 1, 2796),
    (2797, 1, 2804)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 60 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_a : pmhData_a.all pmhEntryValid := by
  native_decide

def pmhData_b : List (ℕ × ℕ × ℕ) :=
  [
    (2803, 1, 2812),
    (2819, 1, 2824),
    (2833, 1, 2840),
    (2843, 1, 2848),
    (2851, 1, 2856),
    (2887, 1, 2894),
    (2909, 1, 2916),
    (2917, 1, 2924),
    (2953, 1, 2960),
    (2957, 1, 2964),
    (2999, 1, 3008),
    (3001, 1, 3008),
    (3011, 1, 3018),
    (3023, 1, 3032),
    (3041, 1, 3048),
    (3061, 1, 3072),
    (3083, 1, 3088),
    (3109, 1, 3114),
    (3121, 1, 3128),
    (3137, 1, 3142),
    (3163, 1, 3168),
    (3181, 1, 3188),
    (3209, 1, 3216),
    (3221, 1, 3228),
    (3251, 1, 3258),
    (3257, 1, 3264),
    (3259, 1, 3264),
    (3299, 1, 3306),
    (3301, 1, 3308),
    (3313, 1, 3320),
    (3319, 1, 3328),
    (3323, 1, 3328),
    (3329, 1, 3334),
    (3331, 1, 3336),
    (3347, 1, 3352),
    (3361, 1, 3368),
    (3371, 1, 3376),
    (3373, 1, 3380),
    (3389, 1, 3394),
    (3391, 1, 3396),
    (3457, 1, 3464),
    (3463, 1, 3470),
    (3469, 1, 3476),
    (3499, 1, 3506),
    (3529, 1, 3536),
    (3539, 1, 3548),
    (3557, 1, 3566),
    (3559, 1, 3568),
    (3571, 1, 3580),
    (3581, 1, 3584),
    (3617, 1, 3624),
    (3643, 1, 3648),
    (3659, 1, 3664),
    (3671, 1, 3680),
    (3673, 1, 3680),
    (3691, 1, 3698),
    (3701, 1, 3710),
    (3719, 1, 3726),
    (3727, 1, 3734),
    (3739, 1, 3744)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 60 prime bit computations
set_option linter.style.native false in
-- native_decide used for Lean-checked computation of prime bit verifications
theorem pmh_all_verified_b : pmhData_b.all pmhEntryValid := by
  native_decide

def pmhData_c : List (ℕ × ℕ × ℕ) :=
  [
    (3761, 1, 3768),
    (3767, 1, 3776),
    (3779, 1, 3786),
    (3793, 1, 3800),
    (3803, 1, 3810),
    (3823, 1, 3832),
    (3833, 1, 3840),
    (3847, 1, 3854),
    (3911, 1, 3920),
    (3917, 1, 3924),
    (3929, 1, 3936),
    (3931, 1, 3938),
    (3947, 1, 3956)
  ]

set_option maxHeartbeats 400000000 in
-- Raised heartbeat limit for Lean verification of 13 prime bit computations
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

end PrimeMultiplesBatch5
