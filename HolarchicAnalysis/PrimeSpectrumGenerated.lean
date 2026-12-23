import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Defs
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.PrimeSpectrumStability

set_option linter.style.header false
set_option linter.style.native false
set_option linter.style.longLine false
set_option linter.style.docString false

/-!
# Prime Spectrum of e-2: Verified Primes

Auto-generated proof. For each prime p with verified bit agreement,
we prove bitR p (Real.exp 1 - 2) = 1 using the bit agreement theorem.

The bit agreement condition is verified by `norm_num` on concrete
rational numbers (up to ~400 digits, N <= 208).

The `longLine` linter is disabled because `norm_num` proofs on large
concrete rationals necessarily exceed 100 characters.
-/

open Finset
open Set
open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability


/-! ### Prime 3: N=10, position=3 -/

lemma bit3_eMinusTwo_eq_one : bitR 3 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 10 := by omega
  have hk : 1 ≤ 3 := by omega
  have hk2 : 3 ≤ padicValNat 2 (Nat.factorial 10) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(3-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 10))
      ≤ Int.fract ((2:ℝ)^(3-1) * ((factorialPartialSumNum 10 : ℝ)/(Nat.factorial 10 : ℝ))) := by
    have hA : factorialPartialSumNum 10 = 2606501 := by native_decide
    have hfn : Nat.factorial 10 = 3628800 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 10) = 8 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(3-1) * ((factorialPartialSumNum 10 : ℝ)/(Nat.factorial 10 : ℝ)))
      < 1 - (2:ℝ)^(3-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 10)) := by
    have hA : factorialPartialSumNum 10 = 2606501 := by native_decide
    have hfn : Nat.factorial 10 = 3628800 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 10) = 8 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 3 ((factorialPartialSumNum 10 : ℝ)/(Nat.factorial 10 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 10 = 2606501 := by native_decide
    have hfn : Nat.factorial 10 = 3628800 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 5: N=16, position=10 -/

lemma bit10_eMinusTwo_eq_one : bitR 10 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 16 := by omega
  have hk : 1 ≤ 10 := by omega
  have hk2 : 10 ≤ padicValNat 2 (Nat.factorial 16) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(10-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 16))
      ≤ Int.fract ((2:ℝ)^(10-1) * ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ))) := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 16) = 15 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(10-1) * ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ)))
      < 1 - (2:ℝ)^(10-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 16)) := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 16) = 15 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 10 ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 7: N=16, position=7 -/

lemma bit7_eMinusTwo_eq_one : bitR 7 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 16 := by omega
  have hk : 1 ≤ 7 := by omega
  have hk2 : 7 ≤ padicValNat 2 (Nat.factorial 16) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(7-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 16))
      ≤ Int.fract ((2:ℝ)^(7-1) * ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ))) := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 16) = 15 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(7-1) * ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ)))
      < 1 - (2:ℝ)^(7-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 16)) := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 16) = 15 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 7 ((factorialPartialSumNum 16 : ℝ)/(Nat.factorial 16 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 16 = 15028459777217 := by native_decide
    have hfn : Nat.factorial 16 = 20922789888000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 11: N=18, position=11 -/

lemma bit11_eMinusTwo_eq_one : bitR 11 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 18 := by omega
  have hk : 1 ≤ 11 := by omega
  have hk2 : 11 ≤ padicValNat 2 (Nat.factorial 18) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(11-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 18))
      ≤ Int.fract ((2:ℝ)^(11-1) * ((factorialPartialSumNum 18 : ℝ)/(Nat.factorial 18 : ℝ))) := by
    have hA : factorialPartialSumNum 18 = 4598708691828421 := by native_decide
    have hfn : Nat.factorial 18 = 6402373705728000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 18) = 16 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(11-1) * ((factorialPartialSumNum 18 : ℝ)/(Nat.factorial 18 : ℝ)))
      < 1 - (2:ℝ)^(11-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 18)) := by
    have hA : factorialPartialSumNum 18 = 4598708691828421 := by native_decide
    have hfn : Nat.factorial 18 = 6402373705728000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 18) = 16 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 11 ((factorialPartialSumNum 18 : ℝ)/(Nat.factorial 18 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 18 = 4598708691828421 := by native_decide
    have hfn : Nat.factorial 18 = 6402373705728000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 13: N=32, position=26 -/

lemma bit26_eMinusTwo_eq_one : bitR 26 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 32 := by omega
  have hk : 1 ≤ 26 := by omega
  have hk2 : 26 ≤ padicValNat 2 (Nat.factorial 32) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(26-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 32))
      ≤ Int.fract ((2:ℝ)^(26-1) * ((factorialPartialSumNum 32 : ℝ)/(Nat.factorial 32 : ℝ))) := by
    have hA : factorialPartialSumNum 32 = 189002098676692260611059269296151425 := by native_decide
    have hfn : Nat.factorial 32 = 263130836933693530167218012160000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 32) = 31 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(26-1) * ((factorialPartialSumNum 32 : ℝ)/(Nat.factorial 32 : ℝ)))
      < 1 - (2:ℝ)^(26-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 32)) := by
    have hA : factorialPartialSumNum 32 = 189002098676692260611059269296151425 := by native_decide
    have hfn : Nat.factorial 32 = 263130836933693530167218012160000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 32) = 31 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 26 ((factorialPartialSumNum 32 : ℝ)/(Nat.factorial 32 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 32 = 189002098676692260611059269296151425 := by native_decide
    have hfn : Nat.factorial 32 = 263130836933693530167218012160000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 17: N=56, position=51 -/

lemma bit51_eMinusTwo_eq_one : bitR 51 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 56 := by omega
  have hk : 1 ≤ 51 := by omega
  have hk2 : 51 ≤ padicValNat 2 (Nat.factorial 56) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(51-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 56))
      ≤ Int.fract ((2:ℝ)^(51-1) * ((factorialPartialSumNum 56 : ℝ)/(Nat.factorial 56 : ℝ))) := by
    have hA : factorialPartialSumNum 56 = 510697365680276341567829457590467722972615535474383391541624845124109756257 := by native_decide
    have hfn : Nat.factorial 56 = 710998587804863451854045647463724949736497978881168458687447040000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 56) = 53 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(51-1) * ((factorialPartialSumNum 56 : ℝ)/(Nat.factorial 56 : ℝ)))
      < 1 - (2:ℝ)^(51-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 56)) := by
    have hA : factorialPartialSumNum 56 = 510697365680276341567829457590467722972615535474383391541624845124109756257 := by native_decide
    have hfn : Nat.factorial 56 = 710998587804863451854045647463724949736497978881168458687447040000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 56) = 53 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 51 ((factorialPartialSumNum 56 : ℝ)/(Nat.factorial 56 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 56 = 510697365680276341567829457590467722972615535474383391541624845124109756257 := by native_decide
    have hfn : Nat.factorial 56 = 710998587804863451854045647463724949736497978881168458687447040000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 19: N=84, position=76 -/

lemma bit76_eMinusTwo_eq_one : bitR 76 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 84 := by omega
  have hk : 1 ≤ 76 := by omega
  have hk2 : 76 ≤ padicValNat 2 (Nat.factorial 84) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(76-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 84))
      ≤ Int.fract ((2:ℝ)^(76-1) * ((factorialPartialSumNum 84 : ℝ)/(Nat.factorial 84 : ℝ))) := by
    have hA : factorialPartialSumNum 84 = 2380558463807954072698155596063895984354914569965124890259465291269585401182472079152496754753401177805579316077155268216627585 := by native_decide
    have hfn : Nat.factorial 84 = 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 84) = 81 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(76-1) * ((factorialPartialSumNum 84 : ℝ)/(Nat.factorial 84 : ℝ)))
      < 1 - (2:ℝ)^(76-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 84)) := by
    have hA : factorialPartialSumNum 84 = 2380558463807954072698155596063895984354914569965124890259465291269585401182472079152496754753401177805579316077155268216627585 := by native_decide
    have hfn : Nat.factorial 84 = 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 84) = 81 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 76 ((factorialPartialSumNum 84 : ℝ)/(Nat.factorial 84 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 84 = 2380558463807954072698155596063895984354914569965124890259465291269585401182472079152496754753401177805579316077155268216627585 := by native_decide
    have hfn : Nat.factorial 84 = 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 23: N=52, position=46 -/

lemma bit46_eMinusTwo_eq_one : bitR 46 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 52 := by omega
  have hk : 1 ≤ 46 := by omega
  have hk2 : 46 ≤ padicValNat 2 (Nat.factorial 52) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(46-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 52))
      ≤ Int.fract ((2:ℝ)^(46-1) * ((factorialPartialSumNum 52 : ℝ)/(Nat.factorial 52 : ℝ))) := by
    have hA : factorialPartialSumNum 52 = 57935301541955532590939659123860768848935847181879826061788691624705 := by native_decide
    have hfn : Nat.factorial 52 = 80658175170943878571660636856403766975289505440883277824000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 52) = 49 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(46-1) * ((factorialPartialSumNum 52 : ℝ)/(Nat.factorial 52 : ℝ)))
      < 1 - (2:ℝ)^(46-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 52)) := by
    have hA : factorialPartialSumNum 52 = 57935301541955532590939659123860768848935847181879826061788691624705 := by native_decide
    have hfn : Nat.factorial 52 = 80658175170943878571660636856403766975289505440883277824000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 52) = 49 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 46 ((factorialPartialSumNum 52 : ℝ)/(Nat.factorial 52 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 52 = 57935301541955532590939659123860768848935847181879826061788691624705 := by native_decide
    have hfn : Nat.factorial 52 = 80658175170943878571660636856403766975289505440883277824000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 29: N=64, position=58 -/

lemma bit58_eMinusTwo_eq_one : bitR 58 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 64 := by omega
  have hk : 1 ≤ 58 := by omega
  have hk2 : 58 ≤ padicValNat 2 (Nat.factorial 64) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(58-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64))
      ≤ Int.fract ((2:ℝ)^(58-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ))) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(58-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)))
      < 1 - (2:ℝ)^(58-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64)) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 58 ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 31: N=36, position=31 -/

lemma bit31_eMinusTwo_eq_one : bitR 31 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 36 := by omega
  have hk : 1 ≤ 31 := by omega
  have hk2 : 31 ≤ padicValNat 2 (Nat.factorial 36) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(31-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 36))
      ≤ Int.fract ((2:ℝ)^(31-1) * ((factorialPartialSumNum 36 : ℝ)/(Nat.factorial 36 : ℝ))) := by
    have hA : factorialPartialSumNum 36 = 267196046941213382671066710189355192595137 := by native_decide
    have hfn : Nat.factorial 36 = 371993326789901217467999448150835200000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 36) = 34 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(31-1) * ((factorialPartialSumNum 36 : ℝ)/(Nat.factorial 36 : ℝ)))
      < 1 - (2:ℝ)^(31-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 36)) := by
    have hA : factorialPartialSumNum 36 = 267196046941213382671066710189355192595137 := by native_decide
    have hfn : Nat.factorial 36 = 371993326789901217467999448150835200000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 36) = 34 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 31 ((factorialPartialSumNum 36 : ℝ)/(Nat.factorial 36 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 36 = 267196046941213382671066710189355192595137 := by native_decide
    have hfn : Nat.factorial 36 = 371993326789901217467999448150835200000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 37: N=42, position=37 -/

lemma bit37_eMinusTwo_eq_one : bitR 37 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 42 := by omega
  have hk : 1 ≤ 37 := by omega
  have hk2 : 37 ≤ padicValNat 2 (Nat.factorial 42) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(37-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 42))
      ≤ Int.fract ((2:ℝ)^(37-1) * ((factorialPartialSumNum 42 : ℝ)/(Nat.factorial 42 : ℝ))) := by
    have hA : factorialPartialSumNum 42 = 1009190363255683189796537534431711309206868911568165 := by native_decide
    have hfn : Nat.factorial 42 = 1405006117752879898543142606244511569936384000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 42) = 39 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(37-1) * ((factorialPartialSumNum 42 : ℝ)/(Nat.factorial 42 : ℝ)))
      < 1 - (2:ℝ)^(37-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 42)) := by
    have hA : factorialPartialSumNum 42 = 1009190363255683189796537534431711309206868911568165 := by native_decide
    have hfn : Nat.factorial 42 = 1405006117752879898543142606244511569936384000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 42) = 39 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 37 ((factorialPartialSumNum 42 : ℝ)/(Nat.factorial 42 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 42 = 1009190363255683189796537534431711309206868911568165 := by native_decide
    have hfn : Nat.factorial 42 = 1405006117752879898543142606244511569936384000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 41: N=48, position=41 -/

lemma bit41_eMinusTwo_eq_one : bitR 41 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 48 := by omega
  have hk : 1 ≤ 41 := by omega
  have hk2 : 41 ≤ padicValNat 2 (Nat.factorial 48) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(41-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 48))
      ≤ Int.fract ((2:ℝ)^(41-1) * ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ))) := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 48) = 46 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(41-1) * ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ)))
      < 1 - (2:ℝ)^(41-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 48)) := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 48) = 46 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 41 ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 43: N=48, position=43 -/

lemma bit43_eMinusTwo_eq_one : bitR 43 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 48 := by omega
  have hk : 1 ≤ 43 := by omega
  have hk2 : 43 ≤ padicValNat 2 (Nat.factorial 48) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(43-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 48))
      ≤ Int.fract ((2:ℝ)^(43-1) * ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ))) := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 48) = 46 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(43-1) * ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ)))
      < 1 - (2:ℝ)^(43-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 48)) := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 48) = 46 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 43 ((factorialPartialSumNum 48 : ℝ)/(Nat.factorial 48 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 48 = 8916689990143062238886271296804994128256817678129686653398081 := by native_decide
    have hfn : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 47: N=192, position=188 -/

lemma bit188_eMinusTwo_eq_one : bitR 188 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 192 := by omega
  have hk : 1 ≤ 188 := by omega
  have hk2 : 188 ≤ padicValNat 2 (Nat.factorial 192) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(188-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 192))
      ≤ Int.fract ((2:ℝ)^(188-1) * ((factorialPartialSumNum 192 : ℝ)/(Nat.factorial 192 : ℝ))) := by
    have hA : factorialPartialSumNum 192 = 254987745678696244929566471791841603216013663364351934717866288186941968523334214468687083884025168777845143910071378423417173980751653451313035556016405663067136222697585784918143834058891422047417565502963099577531877434534856949156032249093870658564341750321876511597180367762847078594342350785327119932397896369166100045490657330172488631979525361835265 := by native_decide
    have hfn : Nat.factorial 192 = 354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 192) = 190 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(188-1) * ((factorialPartialSumNum 192 : ℝ)/(Nat.factorial 192 : ℝ)))
      < 1 - (2:ℝ)^(188-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 192)) := by
    have hA : factorialPartialSumNum 192 = 254987745678696244929566471791841603216013663364351934717866288186941968523334214468687083884025168777845143910071378423417173980751653451313035556016405663067136222697585784918143834058891422047417565502963099577531877434534856949156032249093870658564341750321876511597180367762847078594342350785327119932397896369166100045490657330172488631979525361835265 := by native_decide
    have hfn : Nat.factorial 192 = 354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 192) = 190 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 188 ((factorialPartialSumNum 192 : ℝ)/(Nat.factorial 192 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 192 = 254987745678696244929566471791841603216013663364351934717866288186941968523334214468687083884025168777845143910071378423417173980751653451313035556016405663067136222697585784918143834058891422047417565502963099577531877434534856949156032249093870658564341750321876511597180367762847078594342350785327119932397896369166100045490657330172488631979525361835265 := by native_decide
    have hfn : Nat.factorial 192 = 354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 53: N=60, position=53 -/

lemma bit53_eMinusTwo_eq_one : bitR 53 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 60 := by omega
  have hk : 1 ≤ 53 := by omega
  have hk2 : 53 ≤ padicValNat 2 (Nat.factorial 60) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(53-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 60))
      ≤ Int.fract ((2:ℝ)^(53-1) * ((factorialPartialSumNum 60 : ℝ)/(Nat.factorial 60 : ℝ))) := by
    have hA : factorialPartialSumNum 60 = 5976813837924037291690284421251065474202033039385222683225605552450286263817381601 := by native_decide
    have hfn : Nat.factorial 60 = 8320987112741390144276341183223364380754172606361245952449277696409600000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 60) = 56 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(53-1) * ((factorialPartialSumNum 60 : ℝ)/(Nat.factorial 60 : ℝ)))
      < 1 - (2:ℝ)^(53-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 60)) := by
    have hA : factorialPartialSumNum 60 = 5976813837924037291690284421251065474202033039385222683225605552450286263817381601 := by native_decide
    have hfn : Nat.factorial 60 = 8320987112741390144276341183223364380754172606361245952449277696409600000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 60) = 56 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 53 ((factorialPartialSumNum 60 : ℝ)/(Nat.factorial 60 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 60 = 5976813837924037291690284421251065474202033039385222683225605552450286263817381601 := by native_decide
    have hfn : Nat.factorial 60 = 8320987112741390144276341183223364380754172606361245952449277696409600000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 59: N=64, position=59 -/

lemma bit59_eMinusTwo_eq_one : bitR 59 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 64 := by omega
  have hk : 1 ≤ 59 := by omega
  have hk2 : 59 ≤ padicValNat 2 (Nat.factorial 64) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(59-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64))
      ≤ Int.fract ((2:ℝ)^(59-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ))) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(59-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)))
      < 1 - (2:ℝ)^(59-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64)) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 59 ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 61: N=64, position=61 -/

lemma bit61_eMinusTwo_eq_one : bitR 61 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 64 := by omega
  have hk : 1 ≤ 61 := by omega
  have hk2 : 61 ≤ padicValNat 2 (Nat.factorial 64) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(61-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64))
      ≤ Int.fract ((2:ℝ)^(61-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ))) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(61-1) * ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)))
      < 1 - (2:ℝ)^(61-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 64)) := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 64) = 63 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 61 ((factorialPartialSumNum 64 : ℝ)/(Nat.factorial 64 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 64 = 91140577658035754837880147706483607441678182666378205941851656483847674043821583651061505 := by native_decide
    have hfn : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 67: N=76, position=67 -/

lemma bit67_eMinusTwo_eq_one : bitR 67 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 76 := by omega
  have hk : 1 ≤ 67 := by omega
  have hk2 : 67 ≤ padicValNat 2 (Nat.factorial 76) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(67-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 76))
      ≤ Int.fract ((2:ℝ)^(67-1) * ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ))) := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 76) = 73 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(67-1) * ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ)))
      < 1 - (2:ℝ)^(67-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 76)) := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 76) = 73 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 67 ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 71: N=76, position=71 -/

lemma bit71_eMinusTwo_eq_one : bitR 71 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 76 := by omega
  have hk : 1 ≤ 71 := by omega
  have hk2 : 71 ≤ padicValNat 2 (Nat.factorial 76) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(71-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 76))
      ≤ Int.fract ((2:ℝ)^(71-1) * ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ))) := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 76) = 73 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(71-1) * ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ)))
      < 1 - (2:ℝ)^(71-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 76)) := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 76) = 73 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 71 ((factorialPartialSumNum 76 : ℝ)/(Nat.factorial 76 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 76 = 1354316581862532581789465151406366494798834532085582546246269144856864313134255536127575057186887293416165036577 := by native_decide
    have hfn : Nat.factorial 76 = 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 79: N=164, position=158 -/

lemma bit158_eMinusTwo_eq_one : bitR 158 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 164 := by omega
  have hk : 1 ≤ 158 := by omega
  have hk2 : 158 ≤ padicValNat 2 (Nat.factorial 164) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(158-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 164))
      ≤ Int.fract ((2:ℝ)^(158-1) * ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ))) := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 164) = 161 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(158-1) * ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ)))
      < 1 - (2:ℝ)^(158-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 164)) := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 164) = 161 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 158 ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 89: N=100, position=89 -/

lemma bit89_eMinusTwo_eq_one : bitR 89 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 100 := by omega
  have hk : 1 ≤ 89 := by omega
  have hk2 : 89 ≤ padicValNat 2 (Nat.factorial 100) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(89-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 100))
      ≤ Int.fract ((2:ℝ)^(89-1) * ((factorialPartialSumNum 100 : ℝ)/(Nat.factorial 100 : ℝ))) := by
    have hA : factorialPartialSumNum 100 = 67034524672238992051872270499746819463715642037534899295589258197014053921926615301057557472839013220760011890673555977107143078015966176709764490323163992001 := by native_decide
    have hfn : Nat.factorial 100 = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 100) = 97 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(89-1) * ((factorialPartialSumNum 100 : ℝ)/(Nat.factorial 100 : ℝ)))
      < 1 - (2:ℝ)^(89-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 100)) := by
    have hA : factorialPartialSumNum 100 = 67034524672238992051872270499746819463715642037534899295589258197014053921926615301057557472839013220760011890673555977107143078015966176709764490323163992001 := by native_decide
    have hfn : Nat.factorial 100 = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 100) = 97 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 89 ((factorialPartialSumNum 100 : ℝ)/(Nat.factorial 100 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 100 = 67034524672238992051872270499746819463715642037534899295589258197014053921926615301057557472839013220760011890673555977107143078015966176709764490323163992001 := by native_decide
    have hfn : Nat.factorial 100 = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 97: N=104, position=97 -/

lemma bit97_eMinusTwo_eq_one : bitR 97 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 104 := by omega
  have hk : 1 ≤ 97 := by omega
  have hk2 : 97 ≤ padicValNat 2 (Nat.factorial 104) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(97-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 104))
      ≤ Int.fract ((2:ℝ)^(97-1) * ((factorialPartialSumNum 104 : ℝ)/(Nat.factorial 104 : ℝ))) := by
    have hA : factorialPartialSumNum 104 = 7397596579033526101620173655934052255842006806227572712602335682473682648891505757786973980296528652113288410435565646019002224945885819813994301363960530093207266465 := by native_decide
    have hfn : Nat.factorial 104 = 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 104) = 101 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(97-1) * ((factorialPartialSumNum 104 : ℝ)/(Nat.factorial 104 : ℝ)))
      < 1 - (2:ℝ)^(97-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 104)) := by
    have hA : factorialPartialSumNum 104 = 7397596579033526101620173655934052255842006806227572712602335682473682648891505757786973980296528652113288410435565646019002224945885819813994301363960530093207266465 := by native_decide
    have hfn : Nat.factorial 104 = 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 104) = 101 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 97 ((factorialPartialSumNum 104 : ℝ)/(Nat.factorial 104 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 104 = 7397596579033526101620173655934052255842006806227572712602335682473682648891505757786973980296528652113288410435565646019002224945885819813994301363960530093207266465 := by native_decide
    have hfn : Nat.factorial 104 = 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 101: N=108, position=101 -/

lemma bit101_eMinusTwo_eq_one : bitR 101 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 108 := by omega
  have hk : 1 ≤ 101 := by omega
  have hk2 : 101 ≤ padicValNat 2 (Nat.factorial 108) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(101-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 108))
      ≤ Int.fract ((2:ℝ)^(101-1) * ((factorialPartialSumNum 108 : ℝ)/(Nat.factorial 108 : ℝ))) := by
    have hA : factorialPartialSumNum 108 = 951466148129176189525491948927549594576518867165283690869846739462391207566269377176657199750493405205529520494156504218052913488712927220865866971234257368476558296231216801 := by native_decide
    have hfn : Nat.factorial 108 = 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 108) = 104 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(101-1) * ((factorialPartialSumNum 108 : ℝ)/(Nat.factorial 108 : ℝ)))
      < 1 - (2:ℝ)^(101-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 108)) := by
    have hA : factorialPartialSumNum 108 = 951466148129176189525491948927549594576518867165283690869846739462391207566269377176657199750493405205529520494156504218052913488712927220865866971234257368476558296231216801 := by native_decide
    have hfn : Nat.factorial 108 = 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 108) = 104 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 101 ((factorialPartialSumNum 108 : ℝ)/(Nat.factorial 108 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 108 = 951466148129176189525491948927549594576518867165283690869846739462391207566269377176657199750493405205529520494156504218052913488712927220865866971234257368476558296231216801 := by native_decide
    have hfn : Nat.factorial 108 = 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 107: N=112, position=107 -/

lemma bit107_eMinusTwo_eq_one : bitR 107 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 112 := by omega
  have hk : 1 ≤ 107 := by omega
  have hk2 : 107 ≤ padicValNat 2 (Nat.factorial 112) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(107-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 112))
      ≤ Int.fract ((2:ℝ)^(107-1) * ((factorialPartialSumNum 112 : ℝ)/(Nat.factorial 112 : ℝ))) := by
    have hA : factorialPartialSumNum 112 = 141825239570967601474289181749716885751705637853619694070278276633307405434641692155751825664504626822046564555412410388661617507695232543405555453654747608382757867137570382369063745 := by native_decide
    have hfn : Nat.factorial 112 = 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 112) = 109 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(107-1) * ((factorialPartialSumNum 112 : ℝ)/(Nat.factorial 112 : ℝ)))
      < 1 - (2:ℝ)^(107-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 112)) := by
    have hA : factorialPartialSumNum 112 = 141825239570967601474289181749716885751705637853619694070278276633307405434641692155751825664504626822046564555412410388661617507695232543405555453654747608382757867137570382369063745 := by native_decide
    have hfn : Nat.factorial 112 = 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 112) = 109 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 107 ((factorialPartialSumNum 112 : ℝ)/(Nat.factorial 112 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 112 = 141825239570967601474289181749716885751705637853619694070278276633307405434641692155751825664504626822046564555412410388661617507695232543405555453654747608382757867137570382369063745 := by native_decide
    have hfn : Nat.factorial 112 = 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 113: N=122, position=113 -/

lemma bit113_eMinusTwo_eq_one : bitR 113 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 122 := by omega
  have hk : 1 ≤ 113 := by omega
  have hk2 : 113 ≤ padicValNat 2 (Nat.factorial 122) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(113-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 122))
      ≤ Int.fract ((2:ℝ)^(113-1) * ((factorialPartialSumNum 122 : ℝ)/(Nat.factorial 122 : ℝ))) := by
    have hA : factorialPartialSumNum 122 = 70930648046886502997811825163504797874138380409052226054145567163028350663400713107123837730579746771729387900269992473380494339144017659133475523987283417537413831028460372709370046183556802948097510885 := by native_decide
    have hfn : Nat.factorial 122 = 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 122) = 117 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(113-1) * ((factorialPartialSumNum 122 : ℝ)/(Nat.factorial 122 : ℝ)))
      < 1 - (2:ℝ)^(113-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 122)) := by
    have hA : factorialPartialSumNum 122 = 70930648046886502997811825163504797874138380409052226054145567163028350663400713107123837730579746771729387900269992473380494339144017659133475523987283417537413831028460372709370046183556802948097510885 := by native_decide
    have hfn : Nat.factorial 122 = 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 122) = 117 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 113 ((factorialPartialSumNum 122 : ℝ)/(Nat.factorial 122 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 122 = 70930648046886502997811825163504797874138380409052226054145567163028350663400713107123837730579746771729387900269992473380494339144017659133475523987283417537413831028460372709370046183556802948097510885 := by native_decide
    have hfn : Nat.factorial 122 = 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 127: N=132, position=127 -/

lemma bit127_eMinusTwo_eq_one : bitR 127 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 132 := by omega
  have hk : 1 ≤ 127 := by omega
  have hk2 : 127 ≤ padicValNat 2 (Nat.factorial 132) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(127-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 132))
      ≤ Int.fract ((2:ℝ)^(127-1) * ((factorialPartialSumNum 132 : ℝ)/(Nat.factorial 132 : ℝ))) := by
    have hA : factorialPartialSumNum 132 = 80321768585292707553062730407380818876729554760736474365424265621973944097752014842850450217009911583044192106138853750966469192916848001807772115742993651271530908667700155165043755837366855090297507895237449742578299189825 := by native_decide
    have hfn : Nat.factorial 132 = 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 132) = 130 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(127-1) * ((factorialPartialSumNum 132 : ℝ)/(Nat.factorial 132 : ℝ)))
      < 1 - (2:ℝ)^(127-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 132)) := by
    have hA : factorialPartialSumNum 132 = 80321768585292707553062730407380818876729554760736474365424265621973944097752014842850450217009911583044192106138853750966469192916848001807772115742993651271530908667700155165043755837366855090297507895237449742578299189825 := by native_decide
    have hfn : Nat.factorial 132 = 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 132) = 130 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 127 ((factorialPartialSumNum 132 : ℝ)/(Nat.factorial 132 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 132 = 80321768585292707553062730407380818876729554760736474365424265621973944097752014842850450217009911583044192106138853750966469192916848001807772115742993651271530908667700155165043755837366855090297507895237449742578299189825 := by native_decide
    have hfn : Nat.factorial 132 = 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 131: N=138, position=131 -/

lemma bit131_eMinusTwo_eq_one : bitR 131 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 138 := by omega
  have hk : 1 ≤ 131 := by omega
  have hk2 : 131 ≤ padicValNat 2 (Nat.factorial 138) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(131-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 138))
      ≤ Int.fract ((2:ℝ)^(131-1) * ((factorialPartialSumNum 138 : ℝ)/(Nat.factorial 138 : ℝ))) := by
    have hA : factorialPartialSumNum 138 = 496892031644237506211846001201465841168623767178312187526916577782902608012573362932058113834765377130401357156945761743095288181886166275282156762397832049584038730748890121244135723281798046029247343695316405287378249739850332653885861 := by native_decide
    have hfn : Nat.factorial 138 = 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 138) = 135 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(131-1) * ((factorialPartialSumNum 138 : ℝ)/(Nat.factorial 138 : ℝ)))
      < 1 - (2:ℝ)^(131-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 138)) := by
    have hA : factorialPartialSumNum 138 = 496892031644237506211846001201465841168623767178312187526916577782902608012573362932058113834765377130401357156945761743095288181886166275282156762397832049584038730748890121244135723281798046029247343695316405287378249739850332653885861 := by native_decide
    have hfn : Nat.factorial 138 = 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 138) = 135 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 131 ((factorialPartialSumNum 138 : ℝ)/(Nat.factorial 138 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 138 = 496892031644237506211846001201465841168623767178312187526916577782902608012573362932058113834765377130401357156945761743095288181886166275282156762397832049584038730748890121244135723281798046029247343695316405287378249739850332653885861 := by native_decide
    have hfn : Nat.factorial 138 = 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 137: N=144, position=137 -/

lemma bit137_eMinusTwo_eq_one : bitR 137 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 144 := by omega
  have hk : 1 ≤ 137 := by omega
  have hk2 : 137 ≤ padicValNat 2 (Nat.factorial 144) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(137-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 144))
      ≤ Int.fract ((2:ℝ)^(137-1) * ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ))) := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 144) = 142 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(137-1) * ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ)))
      < 1 - (2:ℝ)^(137-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 144)) := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 144) = 142 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 137 ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 139: N=144, position=139 -/

lemma bit139_eMinusTwo_eq_one : bitR 139 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 144 := by omega
  have hk : 1 ≤ 139 := by omega
  have hk2 : 139 ≤ padicValNat 2 (Nat.factorial 144) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(139-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 144))
      ≤ Int.fract ((2:ℝ)^(139-1) * ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ))) := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 144) = 142 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(139-1) * ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ)))
      < 1 - (2:ℝ)^(139-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 144)) := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 144) = 142 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 139 ((factorialPartialSumNum 144 : ℝ)/(Nat.factorial 144 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 144 = 3986675202664950030456453032026063305922729320844727709564325485681966803952115165516596742933230380371371803865815960475841445251509083208660372989223065435288179922637499740554432658171723361994259222443087666353574257828184281388601604338241362625 := by native_decide
    have hfn : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 151: N=160, position=151 -/

lemma bit151_eMinusTwo_eq_one : bitR 151 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 160 := by omega
  have hk : 1 ≤ 151 := by omega
  have hk2 : 151 ≤ padicValNat 2 (Nat.factorial 160) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(151-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 160))
      ≤ Int.fract ((2:ℝ)^(151-1) * ((factorialPartialSumNum 160 : ℝ)/(Nat.factorial 160 : ℝ))) := by
    have hA : factorialPartialSumNum 160 = 338650031393945582128924263485347665468697495863189857445016746689452734855378663731580965031185498343735547166036074325145488694363347481722598885901143480378102109431352051820310946839242744846970492444944423869333782228183907097520521180873237479138316769985587705884878717681801601 := by native_decide
    have hfn : Nat.factorial 160 = 471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 160) = 158 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(151-1) * ((factorialPartialSumNum 160 : ℝ)/(Nat.factorial 160 : ℝ)))
      < 1 - (2:ℝ)^(151-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 160)) := by
    have hA : factorialPartialSumNum 160 = 338650031393945582128924263485347665468697495863189857445016746689452734855378663731580965031185498343735547166036074325145488694363347481722598885901143480378102109431352051820310946839242744846970492444944423869333782228183907097520521180873237479138316769985587705884878717681801601 := by native_decide
    have hfn : Nat.factorial 160 = 471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 160) = 158 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 151 ((factorialPartialSumNum 160 : ℝ)/(Nat.factorial 160 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 160 = 338650031393945582128924263485347665468697495863189857445016746689452734855378663731580965031185498343735547166036074325145488694363347481722598885901143480378102109431352051820310946839242744846970492444944423869333782228183907097520521180873237479138316769985587705884878717681801601 := by native_decide
    have hfn : Nat.factorial 160 = 471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 157: N=164, position=157 -/

lemma bit157_eMinusTwo_eq_one : bitR 157 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 164 := by omega
  have hk : 1 ≤ 157 := by omega
  have hk2 : 157 ≤ padicValNat 2 (Nat.factorial 164) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(157-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 164))
      ≤ Int.fract ((2:ℝ)^(157-1) * ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ))) := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 164) = 161 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(157-1) * ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ)))
      < 1 - (2:ℝ)^(157-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 164)) := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 164) = 161 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 157 ((factorialPartialSumNum 164 : ℝ)/(Nat.factorial 164 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 164 = 236114937616213068008951061778490364357091114104456585883800934874208914153672169970675736320846438645664633386945467870141022012930519249316896846965912123590585394220615629330813723286506907675010030951725749666538549844274069918575418200305670469112433270956033882301983620294065663823219905 := by native_decide
    have hfn : Nat.factorial 164 = 328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 163: N=170, position=163 -/

lemma bit163_eMinusTwo_eq_one : bitR 163 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 170 := by omega
  have hk : 1 ≤ 163 := by omega
  have hk2 : 163 ≤ padicValNat 2 (Nat.factorial 170) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(163-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 170))
      ≤ Int.fract ((2:ℝ)^(163-1) * ((factorialPartialSumNum 170 : ℝ)/(Nat.factorial 170 : ℝ))) := by
    have hA : factorialPartialSumNum 170 = 5212869758050656340560320244672131646431802572616855998910563955796684499863194817476778668764818499186528165016157647329828449292481161403623614584198169263268008304875709348543846925826458261877086508190492124907082603543367291218208658712972356682801177726009136861560185041119563262820152445189830814501 := by native_decide
    have hfn : Nat.factorial 170 = 7257415615307998967396728211129263114716991681296451376543577798900561843401706157852350749242617459511490991237838520776666022565442753025328900773207510902400430280058295603966612599658257104398558294257568966313439612262571094946806711205568880457193340212661452800000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 170) = 166 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(163-1) * ((factorialPartialSumNum 170 : ℝ)/(Nat.factorial 170 : ℝ)))
      < 1 - (2:ℝ)^(163-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 170)) := by
    have hA : factorialPartialSumNum 170 = 5212869758050656340560320244672131646431802572616855998910563955796684499863194817476778668764818499186528165016157647329828449292481161403623614584198169263268008304875709348543846925826458261877086508190492124907082603543367291218208658712972356682801177726009136861560185041119563262820152445189830814501 := by native_decide
    have hfn : Nat.factorial 170 = 7257415615307998967396728211129263114716991681296451376543577798900561843401706157852350749242617459511490991237838520776666022565442753025328900773207510902400430280058295603966612599658257104398558294257568966313439612262571094946806711205568880457193340212661452800000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 170) = 166 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 163 ((factorialPartialSumNum 170 : ℝ)/(Nat.factorial 170 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 170 = 5212869758050656340560320244672131646431802572616855998910563955796684499863194817476778668764818499186528165016157647329828449292481161403623614584198169263268008304875709348543846925826458261877086508190492124907082603543367291218208658712972356682801177726009136861560185041119563262820152445189830814501 := by native_decide
    have hfn : Nat.factorial 170 = 7257415615307998967396728211129263114716991681296451376543577798900561843401706157852350749242617459511490991237838520776666022565442753025328900773207510902400430280058295603966612599658257104398558294257568966313439612262571094946806711205568880457193340212661452800000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 181: N=188, position=181 -/

lemma bit181_eMinusTwo_eq_one : bitR 181 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 188 := by omega
  have hk : 1 ≤ 181 := by omega
  have hk2 : 181 ≤ padicValNat 2 (Nat.factorial 188) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(181-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 188))
      ≤ Int.fract ((2:ℝ)^(181-1) * ((factorialPartialSumNum 188 : ℝ)/(Nat.factorial 188 : ℝ))) := by
    have hA : factorialPartialSumNum 188 = 193628512148590830723525709841188439892158819098745456814746812392672988374421466749734316676308439420921431637794568244632005816812954685373807825884098382733253702398801827593319026049231011866047679844550217452635641115325017013668697820374658239552139989725103941437165885738900557727292792336704484157053343595960052993196172551990074802804961 := by native_decide
    have hfn : Nat.factorial 188 = 269571781544284298416133291969237850331889759411386058500441657475469357377477811407420514478795326355463167934447005929160723948299905153036077797389406914158819208668188720608647906955806219449571005154484913105549235796164642126794190084542303122490376673599519594492511392559690457477160990647779328000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 188) = 183 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(181-1) * ((factorialPartialSumNum 188 : ℝ)/(Nat.factorial 188 : ℝ)))
      < 1 - (2:ℝ)^(181-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 188)) := by
    have hA : factorialPartialSumNum 188 = 193628512148590830723525709841188439892158819098745456814746812392672988374421466749734316676308439420921431637794568244632005816812954685373807825884098382733253702398801827593319026049231011866047679844550217452635641115325017013668697820374658239552139989725103941437165885738900557727292792336704484157053343595960052993196172551990074802804961 := by native_decide
    have hfn : Nat.factorial 188 = 269571781544284298416133291969237850331889759411386058500441657475469357377477811407420514478795326355463167934447005929160723948299905153036077797389406914158819208668188720608647906955806219449571005154484913105549235796164642126794190084542303122490376673599519594492511392559690457477160990647779328000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 188) = 183 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 181 ((factorialPartialSumNum 188 : ℝ)/(Nat.factorial 188 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 188 = 193628512148590830723525709841188439892158819098745456814746812392672988374421466749734316676308439420921431637794568244632005816812954685373807825884098382733253702398801827593319026049231011866047679844550217452635641115325017013668697820374658239552139989725103941437165885738900557727292792336704484157053343595960052993196172551990074802804961 := by native_decide
    have hfn : Nat.factorial 188 = 269571781544284298416133291969237850331889759411386058500441657475469357377477811407420514478795326355463167934447005929160723948299905153036077797389406914158819208668188720608647906955806219449571005154484913105549235796164642126794190084542303122490376673599519594492511392559690457477160990647779328000000000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 191: N=196, position=191 -/

lemma bit191_eMinusTwo_eq_one : bitR 191 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 196 := by omega
  have hk : 1 ≤ 191 := by omega
  have hk2 : 191 ≤ padicValNat 2 (Nat.factorial 196) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(191-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 196))
      ≤ Int.fract ((2:ℝ)^(191-1) * ((factorialPartialSumNum 196 : ℝ)/(Nat.factorial 196 : ℝ))) := by
    have hA : factorialPartialSumNum 196 = 364895939858880686357391079923647695017006452568557849639576680270933290907924976533980156196708321517706576507895713296528770353318736273789675525961358489173312286288287725969354505639317742500723392394617513988878073768425304232887272094965288792666263723430385987270810596544058606505396379913543212896727942610352000246262642748926486165884827792209291626661697 := by native_decide
    have hfn : Nat.factorial 196 = 508012211086704676250273578534744855832729752494702698292997143104359057480013603705540137242115195719262628671043031667501252088161309228461647972823682280495348903461291560889483687823263915860291345617137392657194686983749887501702176113098676677779711031060019608283576803094698692188285748113739606947612227692134400000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 196) = 193 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(191-1) * ((factorialPartialSumNum 196 : ℝ)/(Nat.factorial 196 : ℝ)))
      < 1 - (2:ℝ)^(191-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 196)) := by
    have hA : factorialPartialSumNum 196 = 364895939858880686357391079923647695017006452568557849639576680270933290907924976533980156196708321517706576507895713296528770353318736273789675525961358489173312286288287725969354505639317742500723392394617513988878073768425304232887272094965288792666263723430385987270810596544058606505396379913543212896727942610352000246262642748926486165884827792209291626661697 := by native_decide
    have hfn : Nat.factorial 196 = 508012211086704676250273578534744855832729752494702698292997143104359057480013603705540137242115195719262628671043031667501252088161309228461647972823682280495348903461291560889483687823263915860291345617137392657194686983749887501702176113098676677779711031060019608283576803094698692188285748113739606947612227692134400000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 196) = 193 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 191 ((factorialPartialSumNum 196 : ℝ)/(Nat.factorial 196 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 196 = 364895939858880686357391079923647695017006452568557849639576680270933290907924976533980156196708321517706576507895713296528770353318736273789675525961358489173312286288287725969354505639317742500723392394617513988878073768425304232887272094965288792666263723430385987270810596544058606505396379913543212896727942610352000246262642748926486165884827792209291626661697 := by native_decide
    have hfn : Nat.factorial 196 = 508012211086704676250273578534744855832729752494702698292997143104359057480013603705540137242115195719262628671043031667501252088161309228461647972823682280495348903461291560889483687823263915860291345617137392657194686983749887501702176113098676677779711031060019608283576803094698692188285748113739606947612227692134400000000000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 193: N=200, position=193 -/

lemma bit193_eMinusTwo_eq_one : bitR 193 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 200 := by omega
  have hk : 1 ≤ 193 := by omega
  have hk2 : 193 ≤ padicValNat 2 (Nat.factorial 200) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(193-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 200))
      ≤ Int.fract ((2:ℝ)^(193-1) * ((factorialPartialSumNum 200 : ℝ)/(Nat.factorial 200 : ℝ))) := by
    have hA : factorialPartialSumNum 200 = 566478614999392902071844579247371719274967476817788865825044854027791353017149961060440312909830430606962576386025811675207168412781714958398515325912820219302029917750645851358593545509295668986532022421029139875877090187365657192938437226381398974940263255285800305615512477526142490212909749557325129177540851152483726839907681593972135471582842995944042041744732904564001 := by native_decide
    have hfn : Nat.factorial 200 = 788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 200) = 197 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(193-1) * ((factorialPartialSumNum 200 : ℝ)/(Nat.factorial 200 : ℝ)))
      < 1 - (2:ℝ)^(193-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 200)) := by
    have hA : factorialPartialSumNum 200 = 566478614999392902071844579247371719274967476817788865825044854027791353017149961060440312909830430606962576386025811675207168412781714958398515325912820219302029917750645851358593545509295668986532022421029139875877090187365657192938437226381398974940263255285800305615512477526142490212909749557325129177540851152483726839907681593972135471582842995944042041744732904564001 := by native_decide
    have hfn : Nat.factorial 200 = 788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 200) = 197 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 193 ((factorialPartialSumNum 200 : ℝ)/(Nat.factorial 200 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 200 = 566478614999392902071844579247371719274967476817788865825044854027791353017149961060440312909830430606962576386025811675207168412781714958398515325912820219302029917750645851358593545509295668986532022421029139875877090187365657192938437226381398974940263255285800305615512477526142490212909749557325129177540851152483726839907681593972135471582842995944042041744732904564001 := by native_decide
    have hfn : Nat.factorial 200 = 788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Prime 199: N=208, position=199 -/

lemma bit199_eMinusTwo_eq_one : bitR 199 (Real.exp 1 - 2) = 1 := by
  have hN : 10 ≤ 208 := by omega
  have hk : 1 ≤ 199 := by omega
  have hk2 : 199 ≤ padicValNat 2 (Nat.factorial 208) := by native_decide
  have hfrac1 : 1/2 + (2:ℝ)^(199-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 208))
      ≤ Int.fract ((2:ℝ)^(199-1) * ((factorialPartialSumNum 208 : ℝ)/(Nat.factorial 208 : ℝ))) := by
    have hA : factorialPartialSumNum 208 = 1731856538566037865735578883620932894588305431070338093788219954932734601359434455993730570865132563554692213475742127392340481344649430537679512816332537844960859380113848863476401924702287747345758632106490646981846765258915157406605559150827204309884474068771843244453470876921036899051203522122975316841010035096017339324180994951297496425811400650107305045703584247422708017350946837144001 := by native_decide
    have hfn : Nat.factorial 208 = 2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 208) = 205 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hfrac2 : Int.fract ((2:ℝ)^(199-1) * ((factorialPartialSumNum 208 : ℝ)/(Nat.factorial 208 : ℝ)))
      < 1 - (2:ℝ)^(199-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial 208)) := by
    have hA : factorialPartialSumNum 208 = 1731856538566037865735578883620932894588305431070338093788219954932734601359434455993730570865132563554692213475742127392340481344649430537679512816332537844960859380113848863476401924702287747345758632106490646981846765258915157406605559150827204309884474068771843244453470876921036899051203522122975316841010035096017339324180994951297496425811400650107305045703584247422708017350946837144001 := by native_decide
    have hfn : Nat.factorial 208 = 2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000 := by native_decide
    have hv2 : padicValNat 2 (Nat.factorial 208) = 205 := by native_decide
    rw [hv2, hA, hfn]
    norm_num
  have hagree := bitR_eMinusTwo_eq_bitR_partialSum_fract_ge hN hk hk2 hfrac1 hfrac2
  have hbit : bitR 199 ((factorialPartialSumNum 208 : ℝ)/(Nat.factorial 208 : ℝ)) = 1 := by
    have hA : factorialPartialSumNum 208 = 1731856538566037865735578883620932894588305431070338093788219954932734601359434455993730570865132563554692213475742127392340481344649430537679512816332537844960859380113848863476401924702287747345758632106490646981846765258915157406605559150827204309884474068771843244453470876921036899051203522122975316841010035096017339324180994951297496425811400650107305045703584247422708017350946837144001 := by native_decide
    have hfn : Nat.factorial 208 = 2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000 := by native_decide
    rw [hA, hfn]
    unfold bitR
    norm_num
  rw [hbit] at hagree
  exact hagree


/-! ### Summary -/

/-- The verified primes whose 1-bit positions are confirmed in e-2. -/
def verifiedPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 79, 89, 97, 101, 107, 113, 127, 131, 137, 139, 151, 157, 163, 181, 191, 193, 199
]

#eval verifiedPrimes.length
