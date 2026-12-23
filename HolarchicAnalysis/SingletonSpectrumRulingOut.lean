/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Large 4 (mistral-large-4-0), Mistral AI
-/

import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.RealEntropy

/-!
# Singleton Prime Spectrum: Number-Theoretic Core

If the prime spectrum of a set S is a singleton {q} (with q prime), then:
1. Every n ∈ S with n > 1 is a power of q: n = q^k for some k ≥ 1.
2. 0 ∉ S (otherwise all primes would divide 0, making the spectrum infinite).
3. Consecutive elements a < b of S (both > 1) satisfy q * a ≤ b.

These are the key number-theoretic facts underlying the singleton ruling-out
theorem: if π's prime spectrum were {q}, its 1-bit positions would be powers
of q with exponentially growing gaps, forcing the irrationality measure of π
to be at least q — contradicting the known bound μ(π) ≤ 7.103 for q ≥ 11.

The analytic assembly (binary truncation error → LiouvilleWith condition)
requires substantial real analysis infrastructure and is not included here.
-/

set_option linter.style.emptyLine false

namespace SingletonSpectrumRulingOut

open Set
open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open RealEntropy

/-! ## 1. Singleton spectrum implies elements are powers of q -/

/-- If the prime spectrum of S is exactly {q} (with q prime), and n ∈ S with
    n > 1, then n is a power of q: n = q^k for some k ≥ 1.

    **Proof:** Since n > 1, n has a prime factor p. Then p ∈ primeDivisors S
    (since p ∣ n and n ∈ S). Since primeDivisors S = {q}, we have p = q.
    The same argument shows every prime factor of n equals q. By
    `Nat.eq_prime_pow_of_unique_prime_dvd`, n = q^k where k is the number of
    prime factors (counted with multiplicity). Since n > 1, k ≥ 1. -/
lemma eq_pow_q_of_mem_of_singleton_spectrum {S : Set ℕ} {q n : ℕ}
    (_hq_prime : Nat.Prime q) (h_singleton : primeDivisors S = {q})
    (hn : n ∈ S) (hn_gt_one : 1 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ n = q ^ k := by
  have hn_pos : n ≠ 0 := by omega
  -- Every prime divisor of n must equal q
  have h_unique : ∀ {d : ℕ}, Nat.Prime d → d ∣ n → d = q := by
    intro d hd_prime hd_dvd
    have hd_mem : d ∈ primeDivisors S := by
      rw [mem_primeDivisors_iff]
      exact ⟨hd_prime, n, hn, hd_dvd⟩
    rw [h_singleton] at hd_mem
    exact Set.mem_singleton_iff.mp hd_mem
  -- Apply the unique prime divisor theorem
  have h_eq := Nat.eq_prime_pow_of_unique_prime_dvd hn_pos h_unique
  -- h_eq : n = q ^ (Nat.primeFactorsList n).length
  set k := (Nat.primeFactorsList n).length with hk_def
  have hk_pos : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at h_eq
    omega
  exact ⟨k, hk_pos, h_eq⟩

/-- If the prime spectrum is {q} and 0 ∈ S, then primeDivisors S would be
    infinite (since every prime divides 0), contradicting the singleton
    assumption. Therefore 0 ∉ S. -/
lemma zero_not_mem_of_singleton_spectrum {S : Set ℕ} {q : ℕ}
    (_hq_prime : Nat.Prime q) (h_singleton : primeDivisors S = {q}) :
    0 ∉ S := by
  intro h0
  have h_all_primes : ∀ p : ℕ, Nat.Prime p → p ∈ primeDivisors S := by
    intro p hp_prime
    rw [mem_primeDivisors_iff]
    exact ⟨hp_prime, 0, h0, Nat.dvd_zero p⟩
  have h_infinite : (primeDivisors S).Infinite :=
    Set.Infinite.mono (fun p hp => h_all_primes p hp) Nat.infinite_setOfPred_prime
  rw [h_singleton] at h_infinite
  simp at h_infinite

/-! ## 2. Ratio bound: consecutive elements have ratio ≥ q -/

/-- If a, b ∈ S with 1 < a < b, primeDivisors S = {q}, and there is no element
    of S strictly between a and b, then q * a ≤ b.

    **Proof:** By the previous lemma, a = q^i and b = q^j for some i, j ≥ 1.
    Since a < b, we have i < j, so j ≥ i+1. Then
    b = q^j ≥ q^{i+1} = q * q^i = q * a. -/
lemma ratio_ge_q_of_singleton_spectrum {S : Set ℕ} {q a b : ℕ}
    (_hq_prime : Nat.Prime q) (h_singleton : primeDivisors S = {q})
    (ha : a ∈ S) (hb : b ∈ S) (ha_gt_one : 1 < a) (ha_lt_b : a < b)
    (_h_consec : ∀ x ∈ S, a < x → b ≤ x) :
    q * a ≤ b := by
  obtain ⟨i, hi, ha_eq⟩ :=
    eq_pow_q_of_mem_of_singleton_spectrum _hq_prime h_singleton ha ha_gt_one
  have hb_gt_one : 1 < b := by omega
  obtain ⟨j, hj, hb_eq⟩ :=
    eq_pow_q_of_mem_of_singleton_spectrum _hq_prime h_singleton hb hb_gt_one
  rw [ha_eq, hb_eq] at ha_lt_b ⊢
  -- Now: q^i < q^j, need q * q^i ≤ q^j
  have hq_pos : 0 < q := Nat.Prime.pos _hq_prime
  have hi_lt_j : i < j := by
    by_contra! h
    have h_le : q ^ j ≤ q ^ i := Nat.pow_le_pow_right hq_pos h
    omega
  have hi_succ_le_j : i + 1 ≤ j := by omega
  -- q * q^i = q^(i+1) ≤ q^j
  rw [show q * q ^ i = q ^ (i + 1) by rw [mul_comm, Nat.pow_succ]]
  exact Nat.pow_le_pow_right hq_pos hi_succ_le_j

/-! ## 3. Binary truncation error bound -/

/-- **Binary truncation error bound**.
    For x ∈ [0,1], truncating the binary expansion after N bits gives
    a rational p/2^N with |x - p/2^N| ≤ 1/2^N.

    **Proof:** Let p = ⌊2^N · x⌋₊. Then p ≤ 2^N·x < p+1, so
    p/2^N ≤ x < (p+1)/2^N = p/2^N + 1/2^N. Hence 0 ≤ x - p/2^N < 1/2^N,
    and therefore |x - p/2^N| < 1/2^N. -/
lemma binary_truncation_error_bound {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (N : ℕ) :
    ∃ p : ℕ, |x - (p : ℝ) / ((2 : ℝ) ^ N)| ≤ 1 / ((2 : ℝ) ^ N) := by
  set p := ⌊(2 : ℝ) ^ N * x⌋₊ with hp_def
  refine ⟨p, ?_⟩
  have h_denom_pos : 0 < (2 : ℝ) ^ N := by positivity
  have h_floor_le : (p : ℝ) ≤ (2 : ℝ) ^ N * x := by
    have h_nonneg : 0 ≤ (2 : ℝ) ^ N * x := by positivity
    have := Nat.floor_le h_nonneg
    -- this : (⌊(2:ℝ)^N * x⌋₊ : ℝ) ≤ (2:ℝ)^N * x
    -- But p is defined as that floor, so we can just use `this`
    simpa [hp_def] using this
  have h_lt_floor_succ : (2 : ℝ) ^ N * x < (p : ℝ) + 1 := by
    have h_nonneg : 0 ≤ (2 : ℝ) ^ N * x := by positivity
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * x)
    -- this : (2:ℝ)^N * x < (⌊(2:ℝ)^N * x⌋₊ : ℝ) + 1
    simpa [hp_def] using this
  -- From h_floor_le: p / 2^N ≤ x
  have h_lower : (p : ℝ) / ((2 : ℝ) ^ N) ≤ x := by
    rw [div_le_iff₀ h_denom_pos]
    rw [mul_comm]
    exact h_floor_le
  -- From h_lt_floor_succ: x < (p+1)/2^N = p/2^N + 1/2^N
  have h_upper : x < (p : ℝ) / ((2 : ℝ) ^ N) + 1 / ((2 : ℝ) ^ N) := by
    have h_eq : ((p : ℝ) + 1) / ((2 : ℝ) ^ N) =
        (p : ℝ) / ((2 : ℝ) ^ N) + 1 / ((2 : ℝ) ^ N) := by ring
    rw [← h_eq]
    -- Need: x < (p+1)/2^N, which is equivalent to x * 2^N < p+1
    rw [lt_div_iff₀ h_denom_pos]
    rw [mul_comm]
    exact h_lt_floor_succ
  -- Now: p/2^N ≤ x < p/2^N + 1/2^N
  -- So 0 ≤ x - p/2^N < 1/2^N
  -- Thus |x - p/2^N| = x - p/2^N < 1/2^N ≤ 1/2^N
  have h_nonneg : 0 ≤ x - (p : ℝ) / ((2 : ℝ) ^ N) := by linarith
  have h_lt : x - (p : ℝ) / ((2 : ℝ) ^ N) < 1 / ((2 : ℝ) ^ N) := by linarith
  rw [abs_of_nonneg h_nonneg]
  exact le_of_lt h_lt

end SingletonSpectrumRulingOut
