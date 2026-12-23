/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.SpectrumAttack
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Lean-verified prime spectrum certificates for `e−2` and `π−3`

This file turns computational bit-certifications into **Lean-verified proofs**
that specific primes lie in the prime spectra of `e−2` and `π−3`.

## Method

1. **Series approximants of `e`** (`expApproxNum`, `exp_one_gt_approx`,
   `exp_one_lt_approx_add`): the order-`n` approximant `A_n/n!` of `e` (with
   `A_n = Σ_{k≤n} n!/k!` an integer) satisfies
   `A_n/n! < e < A_n/n! + 1/(n·n!)` — a rational interval of width `1/(n·n!)`.
2. **Floor certificates** (`floor_two_pow_eMinusTwo_eq`): if that interval pins
   `⌊2^m·(e−2)⌋` to an integer `K` — both side conditions being pure `ℕ`
   arithmetic — then the floor really equals `K`.  The side conditions are
   discharged by `native_decide`, so Lean re-derives the bits of `e−2` from the
   factorial series, independently of any external bit file. Generated native
   axioms are disclosed in `docs/axiom-audit.md`.
3. **Prime membership** (`prime_mem_spectrum_eMinusTwo`): with floors at `m` and
   `m−1` certified, `bitR m (e−2) = 1` follows, so (bridge lemma) `m` is in the
   nat set of `e−2`, and any prime `p ∣ m` lies in `primeSpectrumOfReal (e−2)`.
4. **`π−3`** (`floor_two_pow_piMinusThree_eq`): same pattern using mathlib's
   20-digit bounds `Real.pi_gt_d20`/`Real.pi_lt_d20` (interval width `10^-20`,
   good for `m ≤ 66`).

The generated certificates live in `KernelSpectrumCerts.lean` (produced by
`scripts/gen_kernel_certs.py` from the bit files in `results/`).
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace KernelSpectrum

open Set Finset
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy SpectrumReduction

/-! ## 1. Series approximants of `e` -/

/-- `A_n = Σ_{k=0}^{n} n! / k!` — the numerator of the order-`n` approximant
`A_n / n!` of `e` (each term is an integer since `k! ∣ n!`). -/
def expApproxNum (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.factorial / k.factorial

lemma expApproxNum_cast (n : ℕ) :
    (expApproxNum n : ℝ) = ∑ k ∈ range (n + 1), (n.factorial : ℝ) / (Nat.factorial k : ℝ) := by
  simp only [expApproxNum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hdvd : Nat.factorial k ∣ Nat.factorial n := Nat.factorial_dvd_factorial (by omega)
  have hcast : ((Nat.factorial n / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  field_simp [show (Nat.factorial k : ℝ) ≠ 0 from by exact mod_cast Nat.factorial_ne_zero k]
  exact hcast

/-- The partial sum `Σ_{k≤n} 1/k!` equals `A_n / n!`. -/
lemma sum_inv_factorial_eq (n : ℕ) :
    (∑ k ∈ range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) =
      (expApproxNum n : ℝ) / (n.factorial : ℝ) := by
  calc
    (∑ k ∈ range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ))
        = (∑ k ∈ range (n + 1), ((n.factorial : ℝ) / (Nat.factorial k : ℝ)) / (n.factorial : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      field_simp [show (Nat.factorial k : ℝ) ≠ 0 from by exact mod_cast Nat.factorial_ne_zero k,
        show (n.factorial : ℝ) ≠ 0 from by exact mod_cast Nat.factorial_ne_zero n]
    _ = (∑ k ∈ range (n + 1), (n.factorial : ℝ) / (Nat.factorial k : ℝ)) / (n.factorial : ℝ) := by
      rw [Finset.sum_div]
    _ = (expApproxNum n : ℝ) / (n.factorial : ℝ) := by rw [expApproxNum_cast]

/-! ## 2. Rational bounds on `e` -/

/-- **Lower bound**: `A_n / n! < e` — the series tail beyond `n` is strictly positive. -/
lemma exp_one_gt_approx (n : ℕ) : (expApproxNum n : ℝ) / (n.factorial : ℝ) < Real.exp 1 := by
  have hseries : HasSum (fun k : ℕ => (1 : ℝ) / (Nat.factorial k : ℝ)) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hsummable : Summable (fun k : ℕ => (1 : ℝ) / (Nat.factorial k : ℝ)) := hseries.summable
  have hsplit := Summable.sum_add_tsum_nat_add (n + 1) hsummable
  have htotal : Real.exp 1 = (∑ k ∈ range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) +
      ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + (n + 1)) : ℝ) := by
    linarith [hsplit, hseries.tsum_eq]
  have htail_pos : 0 < ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + (n + 1)) : ℝ) := by
    have h_nonneg : ∀ k, 0 ≤ (1 : ℝ) / (Nat.factorial (k + (n + 1)) : ℝ) := by
      intro k; positivity
    have h_first_pos : 0 < (1 : ℝ) / (Nat.factorial (0 + (n + 1)) : ℝ) := by
      rw [zero_add]
      positivity
    have h_summable_tail : Summable (fun k : ℕ => (1 : ℝ) / (Nat.factorial (k + (n + 1)) : ℝ)) :=
      hsummable.comp_injective (fun a b h => by omega)
    have h_le : (1 : ℝ) / (Nat.factorial (0 + (n + 1)) : ℝ) ≤
        ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (k + (n + 1)) : ℝ) := by
      have := Summable.sum_le_tsum (range 1) (fun k hk => h_nonneg k) h_summable_tail
      simpa [sum_range_one] using this
    exact lt_of_lt_of_le h_first_pos h_le
  rw [htotal, sum_inv_factorial_eq]
  linarith

/-- **Upper bound**: `e < A_n / n! + 1/(n·n!)` for `n ≥ 1` (via mathlib's
`Real.exp_bound'` plus the elementary tail comparison `n(n+2) < (n+1)²`). -/
lemma exp_one_lt_approx_add (n : ℕ) (hn : 0 < n) :
    Real.exp 1 < (expApproxNum n : ℝ) / (n.factorial : ℝ) + 1 / ((n : ℝ) * (n.factorial : ℝ)) := by
  have hbound := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
    (n := n + 1) (by omega)
  simp only [one_pow, one_mul, Nat.cast_add, Nat.cast_one] at hbound
  rw [sum_inv_factorial_eq] at hbound
  have htail_lt : ((n : ℝ) + 1 + 1) / ((Nat.factorial (n + 1) : ℝ) * ((n : ℝ) + 1)) <
      1 / ((n : ℝ) * (n.factorial : ℝ)) := by
    have hnfact_pos : 0 < (n.factorial : ℝ) := by exact mod_cast Nat.factorial_pos n
    have hfact_succ : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [hfact_succ]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnfact_pos]
  linarith

/-! ## 3. Lean floor certificates for `e−2` -/

/-- **Lean floor certificate for `e−2`.** If the order-`n` series approximant pins
`⌊2^m·(e−2)⌋` to `K` — both side conditions are pure `ℕ` arithmetic, checkable by
`native_decide` — then the floor really equals `K`.

The side conditions say: `K ≤ 2^m·lo` and `2^m·hi < K+1`, where
`lo = A_n/n! − 2` and `hi = lo + 1/(n·n!)` bracket `e−2`; they are stated in
subtraction-free `ℕ` form (multiply through by `n!`). -/
lemma floor_two_pow_eMinusTwo_eq (m n K : ℕ) (hn : 0 < n)
    (hlo : K * n.factorial + 2 ^ (m + 1) * n.factorial ≤ 2 ^ m * expApproxNum n)
    (hhi : 2 ^ m * (expApproxNum n * n + 1) < (K + 1 + 2 ^ (m + 1)) * n * n.factorial) :
    ⌊(2 : ℝ) ^ m * (Real.exp 1 - 2)⌋ = (K : ℤ) := by
  rw [Int.floor_eq_iff]
  have hnfact_pos : 0 < (n.factorial : ℝ) := by exact mod_cast Nat.factorial_pos n
  have hn_pos' : 0 < (n : ℝ) := by exact mod_cast hn
  have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hloR : (K : ℝ) * (n.factorial : ℝ) + (2 : ℝ) ^ (m + 1) * (n.factorial : ℝ) ≤
      (2 : ℝ) ^ m * (expApproxNum n : ℝ) := by exact_mod_cast hlo
  have hhiR : (2 : ℝ) ^ m * ((expApproxNum n : ℝ) * (n : ℝ) + 1) <
      ((K : ℝ) + 1 + (2 : ℝ) ^ (m + 1)) * (n : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hhi
  have hlo' : (K : ℝ) ≤ (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2) := by
    have hdiv : (K : ℝ) + (2 : ℝ) ^ (m + 1) ≤
        ((2 : ℝ) ^ m * (expApproxNum n : ℝ)) / (n.factorial : ℝ) := by
      apply (le_div_iff₀ hnfact_pos).mpr
      simpa [add_mul] using hloR
    have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by ring
    rw [h2, mul_div_assoc] at hdiv
    have hgoal : (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2) =
        (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ)) - (2 : ℝ) ^ m * 2 := by ring
    rw [hgoal]
    linarith
  have hhi' : (2 : ℝ) ^ m *
      ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2 + 1 / ((n : ℝ) * (n.factorial : ℝ))) <
      (K : ℝ) + 1 := by
    have hpos_nn : 0 < (n : ℝ) * (n.factorial : ℝ) := mul_pos hn_pos' hnfact_pos
    have hdiv : ((2 : ℝ) ^ m * ((expApproxNum n : ℝ) * (n : ℝ) + 1)) /
        ((n : ℝ) * (n.factorial : ℝ)) < (K : ℝ) + 1 + (2 : ℝ) ^ (m + 1) := by
      apply (div_lt_iff₀ hpos_nn).mpr
      simpa [mul_assoc] using hhiR
    have hL : ((2 : ℝ) ^ m * ((expApproxNum n : ℝ) * (n : ℝ) + 1)) /
        ((n : ℝ) * (n.factorial : ℝ)) =
        (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ) +
          1 / ((n : ℝ) * (n.factorial : ℝ))) := by
      field_simp [hnfact_pos.ne', hn_pos'.ne']
    rw [hL] at hdiv
    have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by ring
    rw [h2] at hdiv
    have hgoal : (2 : ℝ) ^ m *
        ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2 + 1 / ((n : ℝ) * (n.factorial : ℝ))) =
        (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ) +
          1 / ((n : ℝ) * (n.factorial : ℝ))) - (2 : ℝ) ^ m * 2 := by ring
    rw [hgoal]
    linarith
  constructor
  · push_cast
    have hlt : (K : ℝ) < (2 : ℝ) ^ m * (Real.exp 1 - 2) := by
      calc
        (K : ℝ) ≤ (2 : ℝ) ^ m * ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2) := hlo'
        _ < (2 : ℝ) ^ m * (Real.exp 1 - 2) := by
          apply mul_lt_mul_of_pos_left ?_ hpow_pos
          have h := exp_one_gt_approx n
          linarith
    exact le_of_lt hlt
  · push_cast
    calc
      (2 : ℝ) ^ m * (Real.exp 1 - 2) < (2 : ℝ) ^ m *
          ((expApproxNum n : ℝ) / (n.factorial : ℝ) - 2 + 1 / ((n : ℝ) * (n.factorial : ℝ))) := by
        apply mul_lt_mul_of_pos_left ?_ hpow_pos
        have h := exp_one_lt_approx_add n hn
        linarith
      _ < (K : ℝ) + 1 := hhi'

/-- **Layer 1**: the certificate chain proves `m` is a 1-bit position of `e−2`
(i.e. `m` is in the nat set of `e−2`). All arithmetic side conditions are pure
`ℕ` computations. Large generated certificates discharge them with
`native_decide`; `KernelRepresentativeCerts` uses `decide +kernel` or `norm_num`.
In either case, Lean re-derives the relevant bits of `e−2` from the factorial
series, independently of any external bit file. -/
theorem mem_natSet_eMinusTwo_of_cert (m n K K' : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hbit : K = 2 * K' + 1)
    (hlo : K * n.factorial + 2 ^ (m + 1) * n.factorial ≤ 2 ^ m * expApproxNum n)
    (hhi : 2 ^ m * (expApproxNum n * n + 1) < (K + 1 + 2 ^ (m + 1)) * n * n.factorial)
    (hlo' : K' * n.factorial + 2 ^ (m - 1 + 1) * n.factorial ≤ 2 ^ (m - 1) * expApproxNum n)
    (hhi' : 2 ^ (m - 1) * (expApproxNum n * n + 1) < (K' + 1 + 2 ^ (m - 1 + 1)) * n * n.factorial) :
    m ∈ natSetOfReal (Real.exp 1 - 2) := by
  have hfloor : ⌊(2 : ℝ) ^ m * (Real.exp 1 - 2)⌋ = (K : ℤ) :=
    floor_two_pow_eMinusTwo_eq m n K hn hlo hhi
  have hfloor' : ⌊(2 : ℝ) ^ (m - 1) * (Real.exp 1 - 2)⌋ = (K' : ℤ) :=
    floor_two_pow_eMinusTwo_eq (m - 1) n K' hn hlo' hhi'
  have hbitR : bitR m (Real.exp 1 - 2) = 1 := by
    simp only [bitR]
    rw [hfloor, hfloor']
    have hbitZ : (K : ℤ) = 2 * (K' : ℤ) + 1 := by exact_mod_cast hbit
    omega
  have hmem : m ∈ realToInfiniteNatSet (Real.exp 1 - 2) :=
    (mem_realToInfiniteNatSet_iff_bitR_of_irrational eMinusTwo_nonneg eMinusTwo_lt_one
      irrational_eMinusTwo hm).mpr hbitR
  simpa [natSetOfReal] using hmem

/-- **Layer 2**: a prime dividing a nat-set element lies in the prime spectrum. -/
theorem prime_mem_spectrum_of_mem_natSet {x : ℝ} {p m : ℕ} (hp : Nat.Prime p)
    (hmem : m ∈ natSetOfReal x) (hpdvd : p ∣ m) : p ∈ primeSpectrumOfReal x := by
  simp only [primeSpectrumOfReal]
  rw [mem_primeDivisors_iff]
  exact ⟨hp, m, hmem, hpdvd⟩

/-- **Lean certificate: prime `p` lies in the prime spectrum of `e−2`**
(layer 2 applied to the layer-1 nat-set certificate). -/
theorem prime_mem_spectrum_eMinusTwo (p m n K K' : ℕ) (hp : Nat.Prime p) (hm : 0 < m)
    (hpdvd : p ∣ m) (hn : 0 < n) (hbit : K = 2 * K' + 1)
    (hlo : K * n.factorial + 2 ^ (m + 1) * n.factorial ≤ 2 ^ m * expApproxNum n)
    (hhi : 2 ^ m * (expApproxNum n * n + 1) < (K + 1 + 2 ^ (m + 1)) * n * n.factorial)
    (hlo' : K' * n.factorial + 2 ^ (m - 1 + 1) * n.factorial ≤ 2 ^ (m - 1) * expApproxNum n)
    (hhi' : 2 ^ (m - 1) * (expApproxNum n * n + 1) < (K' + 1 + 2 ^ (m - 1 + 1)) * n * n.factorial) :
    p ∈ primeSpectrumOfReal (Real.exp 1 - 2) :=
  prime_mem_spectrum_of_mem_natSet hp
    (mem_natSet_eMinusTwo_of_cert m n K K' hm hn hbit hlo hhi hlo' hhi') hpdvd

/-! ## 4. Lean floor certificates for `π−3` -/

/-- **Lean floor certificate for `π−3`.** mathlib's `Real.pi_gt_d20`/`Real.pi_lt_d20`
pin `π` to a rational interval of width `10^-20`; if that interval pins
`⌊2^m·(π−3)⌋` to `K` (pure `ℕ` arithmetic, checkable by `native_decide`), then the
floor really equals `K`.  Good for `m ≤ 66` (since `2^66 < 10^20`). -/
lemma floor_two_pow_piMinusThree_eq (m K : ℕ)
    (hlo : K * 10 ^ 20 ≤ 2 ^ m * 14159265358979323846)
    (hhi : 2 ^ m * 14159265358979323847 < (K + 1) * 10 ^ 20) :
    ⌊(2 : ℝ) ^ m * (Real.pi - 3)⌋ = (K : ℤ) := by
  rw [Int.floor_eq_iff]
  have h10 : (0 : ℝ) < 10 ^ 20 := by norm_num
  have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hloR : (K : ℝ) * (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ m * (14159265358979323846 : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (2 : ℝ) ^ m * (14159265358979323847 : ℝ) < ((K : ℝ) + 1) * (10 : ℝ) ^ 20 := by
    exact_mod_cast hhi
  have hpi_lo : (3 : ℝ) + (14159265358979323846 : ℝ) / (10 : ℝ) ^ 20 < Real.pi := by
    have h := Real.pi_gt_d20
    have heq : (3 : ℝ) + (14159265358979323846 : ℝ) / (10 : ℝ) ^ 20 =
        (3.14159265358979323846 : ℝ) := by norm_num
    rw [heq]
    exact h
  have hpi_hi : Real.pi < (3 : ℝ) + (14159265358979323847 : ℝ) / (10 : ℝ) ^ 20 := by
    have h := Real.pi_lt_d20
    have heq : (3 : ℝ) + (14159265358979323847 : ℝ) / (10 : ℝ) ^ 20 =
        (3.14159265358979323847 : ℝ) := by norm_num
    rw [heq]
    exact h
  have hlo' : (K : ℝ) ≤ ((2 : ℝ) ^ m * (14159265358979323846 : ℝ)) / (10 : ℝ) ^ 20 := by
    apply (le_div_iff₀ h10).mpr
    simpa [mul_assoc] using hloR
  have hhi' : ((2 : ℝ) ^ m * (14159265358979323847 : ℝ)) / (10 : ℝ) ^ 20 < (K : ℝ) + 1 := by
    apply (div_lt_iff₀ h10).mpr
    simpa [mul_assoc] using hhiR
  constructor
  · push_cast
    have hlt : (K : ℝ) < (2 : ℝ) ^ m * (Real.pi - 3) := by
      calc
        (K : ℝ) ≤ ((2 : ℝ) ^ m * (14159265358979323846 : ℝ)) / (10 : ℝ) ^ 20 := hlo'
        _ = (2 : ℝ) ^ m * ((14159265358979323846 : ℝ) / (10 : ℝ) ^ 20) := by rw [mul_div_assoc]
        _ < (2 : ℝ) ^ m * (Real.pi - 3) := by
          apply mul_lt_mul_of_pos_left ?_ hpow_pos
          linarith
    exact le_of_lt hlt
  · push_cast
    calc
      (2 : ℝ) ^ m * (Real.pi - 3) < (2 : ℝ) ^ m * ((14159265358979323847 : ℝ) / (10 : ℝ) ^ 20) := by
        apply mul_lt_mul_of_pos_left ?_ hpow_pos
        linarith
      _ = ((2 : ℝ) ^ m * (14159265358979323847 : ℝ)) / (10 : ℝ) ^ 20 := by rw [mul_div_assoc]
      _ < (K : ℝ) + 1 := hhi'

/-- **Layer 1**: the certificate chain proves `m` is a 1-bit position of `π−3`
(side conditions discharged by `native_decide` on mathlib's 20-digit π bounds). -/
theorem mem_natSet_piMinusThree_of_cert (m K K' : ℕ) (hm : 0 < m) (hbit : K = 2 * K' + 1)
    (hlo : K * 10 ^ 20 ≤ 2 ^ m * 14159265358979323846)
    (hhi : 2 ^ m * 14159265358979323847 < (K + 1) * 10 ^ 20)
    (hlo' : K' * 10 ^ 20 ≤ 2 ^ (m - 1) * 14159265358979323846)
    (hhi' : 2 ^ (m - 1) * 14159265358979323847 < (K' + 1) * 10 ^ 20) :
    m ∈ natSetOfReal (Real.pi - 3) := by
  have hfloor : ⌊(2 : ℝ) ^ m * (Real.pi - 3)⌋ = (K : ℤ) :=
    floor_two_pow_piMinusThree_eq m K hlo hhi
  have hfloor' : ⌊(2 : ℝ) ^ (m - 1) * (Real.pi - 3)⌋ = (K' : ℤ) :=
    floor_two_pow_piMinusThree_eq (m - 1) K' hlo' hhi'
  have hbitR : bitR m (Real.pi - 3) = 1 := by
    simp only [bitR]
    rw [hfloor, hfloor']
    have hbitZ : (K : ℤ) = 2 * (K' : ℤ) + 1 := by exact_mod_cast hbit
    omega
  have hmem : m ∈ realToInfiniteNatSet (Real.pi - 3) :=
    (mem_realToInfiniteNatSet_iff_bitR_of_irrational piMinusThree_nonneg piMinusThree_lt_one
      irrational_piMinusThree hm).mpr hbitR
  simpa [natSetOfReal] using hmem

/-- **Lean certificate: prime `p` lies in the prime spectrum of `π−3`**
(layer 2 applied to the layer-1 nat-set certificate). -/
theorem prime_mem_spectrum_piMinusThree (p m K K' : ℕ) (hp : Nat.Prime p) (hm : 0 < m)
    (hpdvd : p ∣ m) (hbit : K = 2 * K' + 1)
    (hlo : K * 10 ^ 20 ≤ 2 ^ m * 14159265358979323846)
    (hhi : 2 ^ m * 14159265358979323847 < (K + 1) * 10 ^ 20)
    (hlo' : K' * 10 ^ 20 ≤ 2 ^ (m - 1) * 14159265358979323846)
    (hhi' : 2 ^ (m - 1) * 14159265358979323847 < (K' + 1) * 10 ^ 20) :
    p ∈ primeSpectrumOfReal (Real.pi - 3) :=
  prime_mem_spectrum_of_mem_natSet hp
    (mem_natSet_piMinusThree_of_cert m K K' hm hbit hlo hhi hlo' hhi') hpdvd

end KernelSpectrum
