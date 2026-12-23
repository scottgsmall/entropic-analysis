/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.PrimeSpectrumStability

/-!
# Maximum-Value Method: Analysis and Partial Formalization

## Status

This file formalizes **Lemma 1** (the coprime sum exceeds 1/2) and analyzes
the maximum-value method corrected in `docs/negative-results/maximum-value-gap.md`.

## Key Findings

### Lemma 1 (Proved)
For all M ≥ 1, S(M) = Σ_{n≥1, gcd(n,M)=1} 1/2^n > 1/2.

### The Gap (Documented)
The maximum-value proof in the doc assumes "every 1-bit position has a prime
factor in Q" and deduces e-2 ≤ 1 - S(M) < 1/2, contradicting e-2 > 1/2.

The smooth-set reformulation gives `eNatSet ⊆ smoothNumbers Q` (ALL prime
factors in Q). For positions `n > 1`, this implies the condition needed by the
proof (AT LEAST ONE prime factor in Q). The exception is **position 1**: 1 has
no prime factors, so:
- `1 ∈ smoothNumbers Q` is vacuously true
- "1 has a prime factor in Q" is false

Since e-2 > 1/2, its first binary digit is 1 (b₁ = 1). The smooth-set
condition allows this, but the maximum-value inequality `e-2 ≤ 1 - S(M)`
fails when b₁ = 1 (the 1/2 from position 1 appears on the LHS but not RHS).

### Path Forward
The v₂(N!) positions offer a possible alternative, but no general
positive-density or finite-smooth-set exclusion theorem is proved here.
-/

set_option linter.style.emptyLine false

namespace PrimeSpectrumMaximumValue

open Set
open Filter
open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability

/-! ## 1. The coprime sum S(M) -/

/-- The coprime sum S(M) = Σ_{n≥1, gcd(n,M)=1} 1/2^n. -/
noncomputable def coprimeSum (M : ℕ) : ℝ :=
  ∑' n : ℕ, if Nat.Coprime (n+1) M then ((2 : ℝ)⁻¹) ^ (n+1) else 0

/-- The total sum of 1/2^n over all n ≥ 1 equals 1. -/
lemma total_sum_eq_one : (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n+1)) = 1 := by
  have hgeo : (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ))
      (by norm_num : (2⁻¹ : ℝ) < 1)]
    norm_num
  calc
    (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n+1)) = (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n * (2 : ℝ)⁻¹) := by
      refine tsum_congr (fun n => ?_)
      rw [pow_succ]
    _ = (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) * (2 : ℝ)⁻¹ := by rw [tsum_mul_right]
    _ = 2 * (2 : ℝ)⁻¹ := by rw [hgeo]
    _ = 1 := by norm_num

/-- The geometric series Σ (1/2)^{n+1} is summable. -/
lemma summable_geometric_half : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ (n+1)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ))
    (by norm_num : (2⁻¹ : ℝ) < 1)
  exact h.comp_injective Nat.succ_injective

/-- The coprime sum terms are summable. -/
lemma summable_coprimeSum (M : ℕ) : Summable (fun n : ℕ =>
    if Nat.Coprime (n+1) M then ((2 : ℝ)⁻¹) ^ (n+1) else 0) := by
  apply Summable.of_nonneg_of_le (fun n => by split <;> positivity) (fun n => ?_)
    summable_geometric_half
  split
  · exact le_rfl
  · positivity

/-! ## 2. Lemma 1: S(M) > 1/2 for all M ≥ 1 -/

/-- There exists a prime p > M. -/
lemma exists_prime_gt (M : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ M < p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p, hp_prime, ?_⟩
  omega

/-- **Lemma 1:** For all M ≥ 1, the coprime sum S(M) > 1/2.

Proof: n=1 is always coprime to M (contributing 1/2). Let p be a prime > M
(so p ∤ M). Then p is coprime to M (contributing 1/2^p > 0). All terms are
nonnegative, so S(M) ≥ 1/2 + 1/2^p > 1/2. -/
theorem coprimeSum_gt_half {M : ℕ} (hM : 1 ≤ M) : coprimeSum M > 1/2 := by
  obtain ⟨p, hp_prime, hp_gt⟩ := exists_prime_gt M
  have hp_not_dvd : ¬ p ∣ M := by
    intro hpd
    have h_le : p ≤ M := Nat.le_of_dvd (by omega) hpd
    omega
  have h_coprime_p : Nat.Coprime p M := by
    -- Use the lemma: for prime p, Coprime p M ↔ ¬ p ∣ M
    have h := Nat.Prime.coprime_iff_not_dvd (p := p) (n := M) hp_prime
    -- h : Coprime p M ↔ ¬ p ∣ M
    exact h.mpr hp_not_dvd
  rw [coprimeSum]
  -- Goal: (∑' n, if Coprime (n+1) M then (1/2)^(n+1) else 0) > 1/2
  -- Let's call the summand g n for brevity in comments
  -- g 0 = 1/2 (since Coprime 1 M is true)
  -- g (p-1) = (1/2)^p (since Coprime p M is true)
  -- All g n ≥ 0, so the tsum ≥ g 0 + g (p-1) = 1/2 + (1/2)^p > 1/2
  --
  -- We use `Summable.sum_le_tsum` which says: for summable nonnegative f,
  -- the sum over any finset is ≤ the total tsum.
  let g := fun n : ℕ => if Nat.Coprime (n+1) M then ((2 : ℝ)⁻¹) ^ (n+1) else 0
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n; dsimp [g]; split
    · positivity
    · exact le_rfl
  have hg0 : g 0 = (1/2 : ℝ) := by dsimp [g]; simp
  have hgp : g (p-1) = ((2 : ℝ)⁻¹) ^ p := by
    dsimp [g]
    have h_eq : (p-1 : ℕ)+1 = p := by omega
    rw [h_eq]
    simp [h_coprime_p]
  have h_summable : Summable g := by
    dsimp [g]; exact summable_coprimeSum M
  -- Sum over {0, p-1} is ≤ total tsum
  have h_le : (∑ n ∈ ({0, p-1} : Finset ℕ), g n) ≤ ∑' n, g n :=
    h_summable.sum_le_tsum ({0, p-1} : Finset ℕ) (fun n _ => hg_nonneg n)
  -- Compute the finite sum: it's g 0 + g (p-1) = 1/2 + (1/2)^p
  have h_fin_sum : (∑ n ∈ ({0, p-1} : Finset ℕ), g n) = (1/2 : ℝ) + ((2 : ℝ)⁻¹) ^ p := by
    by_cases h_ne : (0 : ℕ) = p-1
    · have hp1 : p = 1 := by omega
      have := Nat.Prime.two_le hp_prime
      omega
    · rw [Finset.sum_insert (by simpa using h_ne), Finset.sum_singleton, hg0, hgp]
  rw [h_fin_sum] at h_le
  -- Now h_le : 1/2 + (1/2)^p ≤ ∑' n, g n
  -- But the goal is (∑' n, ...) > 1/2 where ... is the explicit expression, not g
  -- We need to relate g to the goal. Since g is defined as that expression, they're equal.
  have h_goal_eq : (∑' n, (if Nat.Coprime (n+1) M then ((2 : ℝ)⁻¹) ^ (n+1) else 0 : ℝ))
      = ∑' n, g n := by
    dsimp [g]
  rw [h_goal_eq]
  -- Now goal is (∑' n, g n) > 1/2
  -- From h_le: 1/2 + (1/2)^p ≤ ∑' n, g n
  -- And (1/2)^p > 0
  have h_pos : 0 < ((2 : ℝ)⁻¹) ^ p := by positivity
  linarith

/-! ## 3. e - 2 > 1/2 -/

/-- e > 5/2, therefore e - 2 > 1/2. -/
lemma e_minus_two_gt_half : Real.exp 1 - 2 > 1/2 := by
  have h : (5/2 : ℝ) < Real.exp 1 := by
    -- Use Real.sum_le_exp_of_nonneg with 4 terms: 1 + 1 + 1/2 + 1/6 = 8/3 > 5/2
    have h_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    -- h_sum : ∑ i ∈ range 4, 1^i / i! ≤ exp 1
    -- Compute the sum: 1/0! + 1/1! + 1/2! + 1/3! = 1 + 1 + 1/2 + 1/6 = 8/3
    have h_sum_eq : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8/3 := by
      norm_num [Finset.sum_range_succ]
    rw [h_sum_eq] at h_sum
    -- Now 8/3 ≤ exp 1, and 5/2 < 8/3
    linarith
  linarith

/-! ## 4. First binary digit of e-2 -/

/-- The first binary digit of e-2 is 1 (since e-2 > 1/2). -/
lemma bitR_one_e_minus_two : bitR 1 (Real.exp 1 - 2) = 1 := by
  rw [bitR_eq_one_iff (by norm_num : 0 < 1) (Real.exp 1 - 2)]
  have h_pow : (2:ℝ)^(1-1 : ℕ) = 1 := by norm_num
  rw [h_pow, one_mul]
  rw [Int.fract_eq_self.mpr ?_]
  · linarith [e_minus_two_gt_half]
  · have hlow : (0 : ℝ) ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
    have hhigh : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
    exact ⟨hlow, hhigh⟩

/-! ## 5. Summary of findings -/

/-
## What's Proved

1. **Lemma 1** (`coprimeSum_gt_half`): S(M) > 1/2 for all M ≥ 1.
   This is the key combinatorial lemma underlying the maximum-value method.

2. **e-2 > 1/2** (`e_minus_two_gt_half`): The basic inequality.

3. **bitR 1 (e-2) = 1** (`bitR_one_e_minus_two`): The first binary digit of e-2 is 1.

## The Gap

The maximum-value proof requires b₁ = 0 to deduce x ≤ 1 - S(M).
But for e-2, b₁ = 1. The smooth-set condition `eNatSet ⊆ smoothNumbers Q`
does NOT force b₁ = 0 because 1 ∈ smoothNumbers Q (vacuously).

Specifically, the inequality `e-2 ≤ 1 - S(M)` is derived from:
  e-2 = Σ b_n/2^n = Σ_{gcd(n,M)>1} b_n/2^n ≤ Σ_{gcd(n,M)>1} 1/2^n = 1 - S(M)

The first equality assumes b_n = 0 for all n with gcd(n,M)=1, including n=1.
But b₁ = 1 for e-2, so the equality fails. The correct inequality when b₁=1 is:
  e-2 = 1/2 + Σ_{n≥2} b_n/2^n ≤ 1/2 + (1 - S(M)) = 3/2 - S(M)

Since S(M) ≤ 1, we get e-2 ≤ 3/2 - S(M) ≤ 1, which does NOT contradict e-2 > 1/2.

## Computational Evidence for Alternative Approach

Using v₂(N!) positions (where v₂(N!) = N - s₂(N) is the 2-adic valuation of N!),
the included `scripts/mine_e2_bits.py` analysis reports a 1-bit density of
49.9863% for `2 ≤ N ≤ 10⁷`; see `results/bitstring_analysis_e2_2pow31.txt`.
This is a finite computation, not a proof of positive density.

Key identity: bit(v₂(N!)) = ⌊A_N / M_N⌋ % 2 where M_N = N!/2^{v₂(N!)} (odd part)
and A_N = Σ_{j=2}^N N!/j!.

The proposal that `{v₂(N!) : bit(v₂(N!)) = 1}` has positive density and is not
contained in any finite smooth set remains **[Conjecture]**. Proving it would
solve the problem; this module does not do so.
-/

end PrimeSpectrumMaximumValue
