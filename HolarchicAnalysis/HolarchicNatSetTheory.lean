/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.HolarchicNatSetDefs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Holarchic Sets of Naturals: Theory

Theorems and lemmas for holarchic sets of natural numbers.
-/

-- Line length linter disabled: mathematical notation often exceeds 100 chars
set_option linter.style.longLine false
-- Unused tactic linter disabled: push_cast is used defensively in complex proofs
set_option linter.unusedTactic false
-- UnnecessarySeqFocus linter disabled: <;> is used intentionally for goal focusing
set_option linter.unnecessarySeqFocus false

-- The whitespace linter is a strict mathlib formatting checker that flags
-- minor spacing differences from the pretty-printer. Disabled for this file
-- as it produces many false positives on mathematical notation.
set_option linter.style.whitespace false

namespace HolarchicNatSet

open HolarchicNatSet.Defs

namespace Theory

open HolarchicSetLike.Defs
open HolarchicNatSet.Defs

/-! ## Binary encoding/decoding definitions (moved from Defs) -/

open Classical in
/-- The tail of the `rS`-sum: the contribution of the positions `k` and up. -/
noncomputable def tailSum (s : Set ℕ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if k ≤ m ∧ m ∈ s then w m else 0

/-- Residual of the *lazy* (non-terminating) binary expansion of `x` after `k` steps:
position `k` is consumed only if the whole remaining weight is exceeded. -/
noncomputable def lazyRes (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if lazyRes x k > w k then lazyRes x k - w k else lazyRes x k

/-- Explicit inverse of infiniteNatSetToReal: the set of positions consumed by the
    lazy expansion of `x`. -/
noncomputable def realToInfiniteNatSet : ℝ → Set ℕ := fun x => {k | lazyRes x k > w k}


-- Lemmas verifying that particular infinite nat sets are indeed infinite

lemma infinite_two_omega : Infinite two_omega := by
  have hinj : Function.Injective (fun (n : Nat) => (Set.Ici n : Set Nat)) :=
    Set.Ici_injective
  have hmem : ∀ n, Set.Ici n ∈ two_omega := by
    intro n
    simp [two_omega, Set.Ici_infinite]
  have : two_omega.Infinite := Set.infinite_of_injective_forall_mem hinj hmem
  exact Set.infinite_coe_iff.mpr this

lemma infinite_two_less_than_omega : Infinite two_less_than_omega := by
  have hinj : Function.Injective (fun (n : Nat) => (Set.Iio n : Set Nat)) :=
    Set.Iio_injective
  have hmem : ∀ n, Set.Iio n ∈ two_less_than_omega := by
    intro n
    simp [two_less_than_omega, Set.finite_Iio]
  have : two_less_than_omega.Infinite := Set.infinite_of_injective_forall_mem hinj hmem
  exact Set.infinite_coe_iff.mpr this

lemma infinite_set_of_all_nat_singletons : Infinite set_of_all_nat_singletons := by
  have hinj : Function.Injective (fun (n : Nat) => ({n} : Set Nat)) :=
    fun n m h => by
      simpa using h
  have hmem : ∀ n, {n} ∈ set_of_all_nat_singletons := by
    intro n
    simp [set_of_all_nat_singletons]
  have : set_of_all_nat_singletons.Infinite := Set.infinite_of_injective_forall_mem hinj hmem
  exact Set.infinite_coe_iff.mpr this


-- Lemmas establishing properties of prime divisors of infinite subsets of ℕ

lemma mem_primeDivisors_iff {S : Set ℕ} {p : ℕ} :
    p ∈ primeDivisors S ↔
      Nat.Prime p ∧ ∃ n, n ∈ S ∧ p ∣ n := by
  rfl

lemma prime_divides_some_member
    {S : Set ℕ} {p : ℕ}
    (hp : p ∈ primeDivisors S) :
    Nat.Prime p ∧ ∃ n, n ∈ S ∧ p ∣ n := by
  exact hp


/-! ## P-smooth counting and prime-divisor infiniteness

If every element of a set `S ⊆ ℕ` has all its prime factors in a finite set `P`,
then `S ∩ [1, N]` has at most `(log₂ N + 1)^|P|` elements.  Consequently, if `S`
grows faster than any power of `log N`, its set of prime divisors must be infinite. -/

/-- The number of `n ∈ [1, N]` all of whose prime factors lie in a finite set `P`
    of primes is at most `(Nat.log 2 N + 1) ^ P.card`. -/
lemma card_filter_primeFactors_subset_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P)).card ≤ (Nat.log 2 N + 1) ^ P.card := by
  classical
  set S := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P) with hS
  by_cases hN0 : N = 0
  · subst hN0; simp [S]
  let f : ℕ → (P → ℕ) := fun n p => n.factorization p.val
  let T : Finset (P → ℕ) := Fintype.piFinset (fun (_ : P) => Finset.Icc 0 (Nat.log 2 N))
  have hTcard : T.card = (Nat.log 2 N + 1) ^ P.card := by
    simp [T, Fintype.card_piFinset, Nat.card_Icc]
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hTcard.le
  · -- MapsTo: f maps S into T
    intro n hn
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hn
    obtain ⟨hnIcc, hnP⟩ := hn
    have hnpos : n ≠ 0 := by
      rw [Finset.mem_Icc] at hnIcc; omega
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    have hp_prime : Nat.Prime p.val := hP p.val p.property
    constructor
    · exact Nat.zero_le _
    · have h_dvd : p.val ^ (n.factorization p.val) ∣ n :=
        (hp_prime.pow_dvd_iff_le_factorization hnpos).mpr le_rfl
      have h_le : p.val ^ (n.factorization p.val) ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hnpos) h_dvd
      have h_leN : p.val ^ (n.factorization p.val) ≤ N := le_trans h_le hnN
      have h_log : n.factorization p.val ≤ Nat.log p.val N :=
        Nat.le_log_of_pow_le hp_prime.one_lt h_leN
      have h_log2 : Nat.log p.val N ≤ Nat.log 2 N :=
        Nat.log_mono (by norm_num) (Nat.Prime.one_lt hp_prime) (le_refl N)
      exact le_trans h_log h_log2
  · -- InjOn: f is injective on S
    intro n₁ hn₁ n₂ hn₂ h_eq
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hn₁ hn₂
    have hn₁pos : n₁ ≠ 0 := by
      rw [Finset.mem_Icc] at hn₁; omega
    have hn₂pos : n₂ ≠ 0 := by
      rw [Finset.mem_Icc] at hn₂; omega
    apply Nat.factorization_inj hn₁pos hn₂pos
    ext p
    by_cases hp : p ∈ P
    · have := congrFun h_eq ⟨p, hp⟩
      simpa [f] using this
    · have h₁ : n₁.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp fun h =>
          hp (hn₁.2 (by simpa [Nat.support_factorization] using h))
      have h₂ : n₂.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp fun h =>
          hp (hn₂.2 (by simpa [Nat.support_factorization] using h))
      simp [h₁, h₂]

open Classical in
/-- Count of elements of `S` in `[1, N]`. -/
noncomputable def countUpTo (S : Set ℕ) (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (· ∈ S)).card

/-- If `primeDivisors S` is finite, then every `n ∈ S` has all prime factors in
    `primeDivisors S`, so `S ∩ [1, N]` is bounded by the P-smooth count. -/
lemma card_S_inter_Icc_le_of_finite_primeDivisors {S : Set ℕ}
    (hfin : (primeDivisors S).Finite) (N : ℕ) :
    countUpTo S N ≤ (Nat.log 2 N + 1) ^ (hfin.toFinset.card) := by
  classical
  set P := hfin.toFinset with hP
  have hP_prime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rw [hP, Set.Finite.mem_toFinset] at hp
    exact hp.1
  have h_sub : ((Finset.Icc 1 N).filter (· ∈ S)) ⊆
      (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnIcc, hnS⟩ := hn
    refine ⟨hnIcc, ?_⟩
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hp_prime, hp_dvd, hn0⟩ := hp
    rw [hP, Set.Finite.mem_toFinset]
    exact ⟨hp_prime, n, hnS, hp_dvd⟩
  rw [countUpTo]
  refine le_trans (Finset.card_le_card h_sub) (card_filter_primeFactors_subset_le P hP_prime N)

/-- **Reduction theorem:** if `S` grows faster than every power of `log₂` — i.e., for
    every `k`, eventually `|S ∩ [1, N]| > (log₂ N + 1)^k` — then `primeDivisors S`
    is infinite.  (Contrapositive of `card_S_inter_Icc_le_of_finite_primeDivisors`.) -/
theorem infinite_primeDivisors_of_superpolynomial {S : Set ℕ}
    (h : ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo S N) :
    (primeDivisors S).Infinite := by
  classical
  by_contra hfin
  rw [Set.Infinite] at hfin
  push Not at hfin
  set k := hfin.toFinset.card with _hk
  have hbound := card_S_inter_Icc_le_of_finite_primeDivisors hfin
  have hevent := h k
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨N₀, hN₀⟩ := hevent
  have hcontra := hN₀ N₀ (le_refl N₀)
  have hle := hbound N₀
  exact absurd hcontra (not_lt.mpr hle)


/-! ## The recursive prime spectrum: transfer of the growth results

The recursive prime divisors of a nat set (primes appearing anywhere in the
full recursive factorization of some member, exponents included) contain the
conventional prime divisors, so every result about `primeDivisors` transfers by
monotonicity; and finiteness of the recursive spectrum implies the same
polylog counting bound, since it implies finiteness of the conventional one. -/

/-- **Reduction theorem, recursive version:** superpolynomial growth of `S`
forces the *recursive* prime divisors of `S` to be infinite. -/
theorem infinite_recursivePrimeDivisors_of_superpolynomial {S : Set ℕ}
    (h : ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo S N) :
    (recursivePrimeDivisors S).Infinite :=
  Set.Infinite.mono (primeDivisors_subset_recursivePrimeDivisors S)
    (infinite_primeDivisors_of_superpolynomial h)

/-- If the *recursive* prime divisors of `S` are finite with `k` elements, then
`|S ∩ [1, N]| ≤ (log₂ N + 1)^k` — the conventional prime divisors are then also
finite, so the `P`-smooth counting bound applies. -/
lemma card_S_inter_Icc_le_of_finite_recursivePrimeDivisors {S : Set ℕ}
    (hfin : (recursivePrimeDivisors S).Finite) (N : ℕ) :
    countUpTo S N ≤ (Nat.log 2 N + 1) ^ (hfin.toFinset.card) := by
  have hsub : (primeDivisors S).Finite :=
    hfin.subset (primeDivisors_subset_recursivePrimeDivisors S)
  have hle := card_S_inter_Icc_le_of_finite_primeDivisors hsub N
  have hcard : hsub.toFinset.card ≤ hfin.toFinset.card :=
    Finset.card_le_card (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact primeDivisors_subset_recursivePrimeDivisors S hx)
  exact le_trans hle (pow_le_pow_right₀ (by omega : 1 ≤ Nat.log 2 N + 1) hcard)


-- Theorems establishing properties of the base-2 Liouville constant and its associated nat set

lemma baseTwoLiouvilleConstant_eq_liouville2 :
    (baseTwoLiouvilleConstant : ℝ) = (liouvilleNumber 2 : ℝ) := by
  classical
    have h_inj : Function.Injective (fun i : ℕ => Nat.factorial (i+1)) := by
      intro a b h
      dsimp at h
      by_cases ha : 1 < a+1
      · exact Nat.succ_injective ((Nat.factorial_inj ha).mp h)
      · have ha1 : a+1 ≤ 1 := by omega
        have h1 : Nat.factorial (a+1) = 1 := (Nat.factorial_eq_one.mpr ha1)
        rw [h1] at h
        have hb1 : b+1 ≤ 1 := (Nat.factorial_eq_one.mp h.symm)
        omega
    set g := fun i : ℕ => Nat.factorial (i+1) with hg
    have h_range_eq : Set.range (Nat.factorial : ℕ → ℕ) = Set.range g := by
      ext n; constructor
      · rintro ⟨i, rfl⟩; cases i with
        | zero => exact ⟨0, by simp [hg]⟩
        | succ i => exact ⟨i, by simp [hg]⟩
      · rintro ⟨i, rfl⟩; exact ⟨i+1, by simp [hg]⟩
    have h_reindex : (∑' n : ℕ, if n ∈ Set.range (Nat.factorial : ℕ → ℕ) then ((2:ℝ)⁻¹)^n else 0)
        = ∑' i : ℕ, ((2:ℝ)⁻¹)^(Nat.factorial (i+1)) := by
      rw [h_range_eq]
      calc
        (∑' n : ℕ, if n ∈ Set.range g then ((2:ℝ)⁻¹)^n else 0)
            = ∑' (x : Set.range g), ((2:ℝ)⁻¹)^(x : ℕ) := by
          simpa [Set.indicator] using (tsum_subtype (Set.range g) (fun n => ((2:ℝ)⁻¹)^n)).symm
        _ = ∑' i : ℕ, ((2:ℝ)⁻¹)^(g i) := by
          rw [← Equiv.tsum_eq (Equiv.ofInjective g h_inj) (fun x => ((2:ℝ)⁻¹)^(x : ℕ))]
          simp [hg]
    have h_split : (∑' i : ℕ, 1 / (2:ℝ) ^ (Nat.factorial i)) =
          (1/2 : ℝ) + ∑' i : ℕ, ((2:ℝ)⁻¹)^(Nat.factorial (i+1)) := by
      have h_geo : Summable (fun i : ℕ => ((1/2 : ℝ))^i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h_summable : Summable (fun i : ℕ => ((2:ℝ)⁻¹)^(Nat.factorial i)) := by
        refine Summable.of_nonneg_of_le (fun i => pow_nonneg (by norm_num) _)
          (fun i => ?_) h_geo
        have hle : i ≤ Nat.factorial i := Nat.self_le_factorial _
        have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) hle
        simpa [inv_pow] using h
      have hsplit := Summable.sum_add_tsum_nat_add 1 h_summable
      have h_eq : (∑' i : ℕ, 1 / (2:ℝ) ^ (Nat.factorial i)) =
          ∑' i : ℕ, ((2:ℝ)⁻¹)^(Nat.factorial i) := by
        refine tsum_congr (fun i => ?_)
        simp [one_div, inv_pow]
      rw [h_eq, ← hsplit, Finset.sum_range_one]
      simp [inv_pow, Nat.factorial_zero]
    have hgoal : (baseTwoLiouvilleConstant : ℝ) =
        (1/2 : ℝ) + (∑' n : ℕ, if n ∈ Set.range (Nat.factorial : ℕ → ℕ)
          then ((2:ℝ)⁻¹)^n else 0) := by
      simp [baseTwoLiouvilleConstant, baseTwoLiouvilleConstantNatSet, infiniteNatSetToReal, rS, w]
    have hgoal2 : (liouvilleNumber 2 : ℝ) = ∑' i : ℕ, 1 / (2:ℝ) ^ (Nat.factorial i) := rfl
    rw [hgoal, hgoal2, h_reindex, h_split]

theorem baseTwoLiouvilleConstant_irrational : Irrational baseTwoLiouvilleConstant := by
  rw [baseTwoLiouvilleConstant_eq_liouville2]
  exact (liouville_liouvilleNumber (by norm_num : 2 ≤ 2)).irrational

theorem baseTwoLiouvilleConstantNatSetPrimeDivisorsInfinite :
    (baseTwoLiouvilleConstantNatSetPrimeDivisors : Set ℕ).Infinite := by
  have h_all_primes : {p : ℕ | Nat.Prime p} ⊆ baseTwoLiouvilleConstantNatSetPrimeDivisors := by
    intro p hp
    have hp_prime : Nat.Prime p := hp
    refine ⟨hp_prime, ?_⟩
    refine ⟨Nat.factorial p, ⟨p, rfl⟩, ?_⟩
    exact Nat.dvd_factorial (Nat.Prime.pos hp_prime) (le_refl p)
  exact Set.Infinite.mono h_all_primes Nat.infinite_setOfPred_prime


-- Lemmas establishing properties of the nat set representation of π

lemma bitR_mem_zero_one {x : ℝ} (_hx0 : 0 ≤ x) (_hx1 : x < 1) {n : ℕ} (hn : 0 < n) :
    bitR n x = 0 ∨ bitR n x = 1 := by
  rw [bitR_eq_floor_two_fract hn x]
  have hfract_nonneg : 0 ≤ Int.fract ((2:ℝ)^(n-1) * x) := Int.fract_nonneg _
  have hfract_lt_one : Int.fract ((2:ℝ)^(n-1) * x) < 1 := Int.fract_lt_one _
  have h_mul_nonneg : 0 ≤ 2 * Int.fract ((2:ℝ)^(n-1) * x) := by nlinarith
  have h_mul_lt_two : 2 * Int.fract ((2:ℝ)^(n-1) * x) < 2 := by nlinarith
  have h_lt_2 : ⌊2 * Int.fract ((2:ℝ)^(n-1) * x)⌋ < (2 : ℤ) := by
    rw [Int.floor_lt]; push_cast; exact h_mul_lt_two
  have h_ge_0 : (0 : ℤ) ≤ ⌊2 * Int.fract ((2:ℝ)^(n-1) * x)⌋ := by
    rw [Int.floor_nonneg]; exact h_mul_nonneg
  omega

lemma bitR_zero_eq_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : bitR 0 x = 0 := by
  unfold bitR
  have hsub : (0:ℕ)-1 = 0 := by omega
  rw [hsub]
  have hfloor : ⌊x⌋ = (0 : ℤ) := by
    rw [Int.floor_eq_zero_iff]; exact ⟨hx0, hx1⟩
  simp [hfloor]

private lemma abs_bitR_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    |(bitR n x : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; rw [bitR_zero_eq_zero hx0 hx1]; simp
  · have h_cases := bitR_mem_zero_one hx0 hx1 (Nat.pos_of_ne_zero hn)
    rcases h_cases with (h | h)
    · simp [h]
    · simp [h]

private lemma binary_expansion_hasSum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => ((bitR (n+1) x : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1))) x := by
  set a := fun n : ℕ => ⌊(2:ℝ)^n * x⌋ with ha_def
  have ha0 : a 0 = 0 := by
    rw [ha_def]
    have hfloor : ⌊x⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_zero_iff]; exact ⟨hx0, hx1⟩
    simpa using hfloor
  have hbit : ∀ n : ℕ, bitR (n+1) x = a (n+1) - 2 * a n := by
    intro n
    have hsub : (n+1 : ℕ)-1 = n := by omega
    unfold bitR a
    rw [hsub]
  -- Partial sum telescopes to a N * 2^{-N}
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ((bitR (n+1) x : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1))) = (a N : ℝ) * (((2:ℝ)⁻¹)^N) := by
    intro N
    induction N with
    | zero => simp [ha0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hbit N]
      push_cast
      have hpow : ((2:ℝ)⁻¹)^(N+1) = ((2:ℝ)⁻¹)^N * ((2:ℝ)⁻¹) := by ring
      rw [hpow]; ring
  -- Bound: x - 2^{-N} < a N * 2^{-N} ≤ x
  have hbound : ∀ N : ℕ, x - ((2:ℝ)⁻¹)^N < (a N : ℝ) * (((2:ℝ)⁻¹)^N) ∧
      (a N : ℝ) * (((2:ℝ)⁻¹)^N) ≤ x := by
    intro N
    have ha_le : (a N : ℝ) ≤ (2:ℝ)^N * x := by
      dsimp [a]; exact mod_cast Int.floor_le ((2:ℝ)^N * x)
    have h_lt : (2:ℝ)^N * x < (a N : ℝ) + 1 := by
      dsimp [a]; exact mod_cast Int.lt_floor_add_one ((2:ℝ)^N * x)
    have hpos : 0 < (2:ℝ)^N := by positivity
    have hinv : ((2:ℝ)⁻¹)^N = ((2:ℝ)^N)⁻¹ := by simp [inv_pow]
    constructor
    · rw [hinv]
      apply (lt_div_iff₀ hpos).mpr
      have h_eq : (x - ((2:ℝ)^N)⁻¹) * (2:ℝ)^N = (2:ℝ)^N * x - 1 := by
        calc
          (x - ((2:ℝ)^N)⁻¹) * (2:ℝ)^N = x * (2:ℝ)^N - ((2:ℝ)^N)⁻¹ * (2:ℝ)^N := by ring
          _ = x * (2:ℝ)^N - 1 := by field_simp [hpos.ne']
          _ = (2:ℝ)^N * x - 1 := by ring
      nlinarith
    · rw [hinv]
      calc
        (a N : ℝ) * ((2:ℝ)^N)⁻¹ ≤ ((2:ℝ)^N * x) * ((2:ℝ)^N)⁻¹ :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
        _ = x := by field_simp [hpos.ne']
  -- Summability of norms
  have h_summable_norm : Summable (fun n : ℕ => ‖((bitR (n+1) x : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1))‖)
      := by
    have h_geo : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^(n+1)) := by
      have h : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact h.comp_injective Nat.succ_injective
    have h_bound : ∀ n, ‖((bitR (n+1) x : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1))‖ ≤ ((2:ℝ)⁻¹)^(n+1) := by
      intro n
      have h_nonneg_pow : 0 ≤ ((2:ℝ)⁻¹)^(n+1) := by positivity
      have h_bit_bound : |(bitR (n+1) x : ℝ)| ≤ 1 := abs_bitR_le_one hx0 hx1 (n+1)
      calc
        ‖((bitR (n+1) x : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1))‖
            = |(bitR (n+1) x : ℝ) * ((2:ℝ)⁻¹)^(n+1)| := by rw [Real.norm_eq_abs]
        _ = |(bitR (n+1) x : ℝ)| * |((2:ℝ)⁻¹)^(n+1)| := by rw [abs_mul]
        _ = |(bitR (n+1) x : ℝ)| * ((2:ℝ)⁻¹)^(n+1) := by rw [abs_of_nonneg h_nonneg_pow]
        _ ≤ 1 * ((2:ℝ)⁻¹)^(n+1) :=
          mul_le_mul_of_nonneg_right h_bit_bound (by positivity)
        _ = ((2:ℝ)⁻¹)^(n+1) := by simp
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) h_bound h_geo
  rw [hasSum_iff_tendsto_nat_of_summable_norm h_summable_norm]
  simp_rw [hpartial]
  -- Show (a N : ℝ) * 2^{-N} → x by squeezing between x - 2^{-N} and x
  have h_tendsto_zero : Filter.Tendsto (fun N : ℕ => ((2:ℝ)⁻¹)^N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h_g_tendsto : Filter.Tendsto (fun N : ℕ => x - ((2:ℝ)⁻¹)^N) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub h_tendsto_zero
  refine Filter.Tendsto.squeeze' h_g_tendsto tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ => (hbound N).1.le⟩
  · exact Filter.eventually_atTop.mpr ⟨0, fun N _ => (hbound N).2⟩

private lemma pi_minus_three_mem_Ico : Real.pi - 3 ∈ Set.Ico (0:ℝ) 1 := by
  have h_low : (0:ℝ) ≤ Real.pi - 3 := by linarith [three_lt_pi]
  have h_high : Real.pi - 3 < 1 := by linarith [pi_lt_four]
  exact ⟨h_low, h_high⟩


-- Theorem showing that the decoded nat set representation of
-- π - 3 does indeed equal π - 3

theorem piMinusThree_eq_pi_minus_three : (piMinusThree : ℝ) = Real.pi - 3 := by
  classical
    rcases pi_minus_three_mem_Ico with ⟨hx0, hx1⟩
    dsimp [piMinusThree, infiniteNatSetToReal, rS, w]
    let f : ℕ → ℝ := fun n => if n ∈ piNatSet then ((2:ℝ)⁻¹)^n else 0
    let g : ℕ → ℝ := fun n => ((bitR n (Real.pi - 3) : ℤ) : ℝ) * ((2:ℝ)⁻¹)^n
    have hfg : ∀ n, f n = g n := by
      intro n
      dsimp [f, g]
      by_cases hn : n = 0
      · subst hn
        have h0 : bitR 0 (Real.pi - 3) = 0 := bitR_zero_eq_zero hx0 hx1
        simp [piNatSet, h0]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        rcases bitR_mem_zero_one hx0 hx1 hn_pos with (hbit | hbit)
        · have h_not_mem : n ∉ piNatSet := by
            rw [mem_piNatSet_iff hn_pos, hbit]; norm_num
          simp [h_not_mem, hbit]
        · have h_mem : n ∈ piNatSet := by
            rw [mem_piNatSet_iff hn_pos]; exact hbit
          simp [h_mem, hbit]
    have h_geo : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h_summable_f : Summable f := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h_geo
      · dsimp [f]; split <;> positivity
      · dsimp [f]; split
        · exact le_rfl
        · positivity
    have h_summable_g : Summable g := by
      apply (summable_congr hfg).mp
      exact h_summable_f
    have h_tsum_eq : ∑' n, f n = ∑' n, g n := tsum_congr hfg
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [bitR_zero_eq_zero hx0 hx1]; simp
    have h_shift := Summable.sum_add_tsum_nat_add 1 h_summable_g
    simp only [Finset.sum_range_one, hg0, zero_add] at h_shift
    have h_binary := binary_expansion_hasSum hx0 hx1
    calc
      ∑' n, f n = ∑' n, g n := h_tsum_eq
      _ = ∑' n, g (n+1) := by linarith [h_shift]
      _ = ∑' n, ((bitR (n+1) (Real.pi - 3) : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1)) := rfl
      _ = Real.pi - 3 := h_binary.tsum_eq

/-! ## Open digit-density statements

The declarations `piNatSet_superpolynomial` and
`factorial_partial_sum_linear_ones` are explicit **[Open]** axioms. Theorems
using them are conditional, not unconditional infinitude proofs. See
`docs/axiom-audit.md` for statements, dependencies, and reproduction commands.
-/

open Classical in
axiom piNatSet_superpolynomial : ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
    (Nat.log 2 N + 1) ^ k < countUpTo piNatSet N

/-- The 1-bit positions of π−3 have infinitely many distinct prime divisors.
    Follows from `piNatSet_superpolynomial` via the P-smooth counting bound. -/
theorem piNatSetPrimeDivisorsInfinite :
    (piNatSetPrimeDivisors : Set ℕ).Infinite :=
  infinite_primeDivisors_of_superpolynomial piNatSet_superpolynomial


-- Theorem establishing that the decoded nat set representation of
-- e - 2 does in fact equal e - 2

private lemma exp_minus_two_mem_Ico : Real.exp 1 - 2 ∈ Set.Ico (0:ℝ) 1 := by
  have h_low : (0:ℝ) ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have h_high : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
  exact ⟨h_low, h_high⟩

theorem eMinusTwo_eq_e_minus_two : (eMinusTwo : ℝ) = Real.exp 1 - 2 := by
  classical
    rcases exp_minus_two_mem_Ico with ⟨hx0, hx1⟩
    dsimp [eMinusTwo, infiniteNatSetToReal, rS, w]
    let f : ℕ → ℝ := fun n => if n ∈ eNatSet then ((2:ℝ)⁻¹)^n else 0
    let g : ℕ → ℝ := fun n => ((bitR n (Real.exp 1 - 2) : ℤ) : ℝ) * ((2:ℝ)⁻¹)^n
    have hfg : ∀ n, f n = g n := by
      intro n
      dsimp [f, g, eNatSet]
      by_cases hn : n = 0
      · subst hn
        have h0 : bitR 0 (Real.exp 1 - 2) = 0 := bitR_zero_eq_zero hx0 hx1
        simp [h0]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        rcases bitR_mem_zero_one hx0 hx1 hn_pos with (hbit | hbit)
        · simp [hbit]
        · simp [hbit, hn_pos]
    have h_geo : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h_summable_f : Summable f := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h_geo
      · dsimp [f]; split <;> positivity
      · dsimp [f]; split
        · exact le_rfl
        · positivity
    have h_summable_g : Summable g := by
      apply (summable_congr hfg).mp
      exact h_summable_f
    have h_tsum_eq : ∑' n, f n = ∑' n, g n := tsum_congr hfg
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [bitR_zero_eq_zero hx0 hx1]; simp
    have h_shift := Summable.sum_add_tsum_nat_add 1 h_summable_g
    simp only [Finset.sum_range_one, hg0, zero_add] at h_shift
    have h_binary := binary_expansion_hasSum hx0 hx1
    calc
      ∑' n, f n = ∑' n, g n := h_tsum_eq
      _ = ∑' n, g (n+1) := by linarith [h_shift]
      _ = ∑' n, ((bitR (n+1) (Real.exp 1 - 2) : ℤ) : ℝ) * (((2:ℝ)⁻¹)^(n+1)) := rfl
      _ = Real.exp 1 - 2 := h_binary.tsum_eq

-- OPEN PROBLEM: whether the 1-bit positions of e−2 grow faster than any power
-- of log₂ is not known.  It would follow if e were normal in base 2 (which
-- gives density 1/2), but normality of e is itself an open problem.
--
-- DIRECTION 1 (factorial-series attack): e−2 = Σ_{n≥2} 1/n!.  Write n! = 2^{v₂(n!)}·m
-- with m odd (Legendre: v₂(n!) = n − s₂(n) ≈ n).  The tail Σ_{n>N} 1/n! is
-- < 2/(N+1)!, hence < 2^{−v₂(N!)} for large N, so the first v₂(N!) binary digits
-- of e−2 are determined by the partial sum Σ_{n=2}^N 1/n!.  If that partial sum
-- has ≥ c·N ones among those v₂(N!) ≈ N bits, then countUpTo grows linearly,
-- which is superpolynomial.  The hard step is the "≥ c·N ones" claim.

/-! ### Direction 1: factorial-series proof architecture for `eNatSet_superpolynomial` -/

/-- `countUpTo S` is monotone in `N`. (Provable.) -/
private lemma countUpTo_monotone {S : Set ℕ} {M N : ℕ} (h : M ≤ N) :
    countUpTo S M ≤ countUpTo S N := by
  classical
  rw [countUpTo, countUpTo]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-! ### Helper lemmas for the factorial-series direction -/

private lemma list_sum_le_length_of_forall_le_one (l : List ℕ) (h : ∀ d ∈ l, d ≤ 1) :
    l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have hl : ∀ d ∈ l, d ≤ 1 := fun d hd => h d (by simp [hd])
    have := ih hl
    omega

private lemma factorial_mul_two_pow_le (N k : ℕ) :
    (Nat.factorial (N+1) : ℝ) * ((2:ℝ)^k) ≤ (Nat.factorial (N+1+k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_eq : (Nat.factorial (N+1+(k+1)) : ℝ) =
        (Nat.factorial (N+1+k) : ℝ) * ((N+1+k+1 : ℕ) : ℝ) := by
      rw [show N+1+(k+1) = (N+1+k)+1 by omega, Nat.factorial_succ, Nat.cast_mul]; ring
    rw [h_eq, pow_succ]
    calc
      (Nat.factorial (N+1) : ℝ) * (((2:ℝ)^k) * 2)
          = ((Nat.factorial (N+1) : ℝ) * ((2:ℝ)^k)) * 2 := by ring
      _ ≤ (Nat.factorial (N+1+k) : ℝ) * 2 :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ (Nat.factorial (N+1+k) : ℝ) * ((N+1+k+1 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast; exact mod_cast (by omega : 2 ≤ N+1+k+1)

private lemma factorial_gt_two_pow_succ (N : ℕ) (_hN : 4 ≤ N) :
    (2:ℕ)^(N+1) < Nat.factorial (N+1) := by
  refine Nat.le_induction (by norm_num) (fun m hm h_ih => ?_) N _hN
  have h_eq : Nat.factorial (m+1) * (m+1+1) = Nat.factorial (m+1+1) := by
    simp [Nat.factorial_succ, mul_comm, mul_left_comm]
  calc
    (2:ℕ)^(m+1+1) = (2:ℕ)^(m+1) * 2 := by rw [pow_succ]
    _ ≤ Nat.factorial (m+1) * 2 := Nat.mul_le_mul_right 2 h_ih.le
    _ < Nat.factorial (m+1) * (m+1+1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos _)
    _ = Nat.factorial (m+1+1) := h_eq

private lemma eventually_poly_lt_two_pow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ (m : ℕ) in Filter.atTop, (((m : ℝ) + 1) ^ k) < c * ((2:ℝ) ^ (m : ℝ)) := by
  have h_tendsto : Filter.Tendsto (fun m : ℕ => (((m : ℝ) ^ k) / ((2:ℝ) ^ (m : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have h_tendsto' : Filter.Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ k) / ((2:ℝ) ^ (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h_bound : ∀ᶠ (m : ℕ) in Filter.atTop, (((m : ℝ) + 1) ^ k) / ((2:ℝ) ^ (m : ℝ)) ≤
        (2:ℝ)^k * (((m : ℝ) ^ k) / ((2:ℝ) ^ (m : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm' : (m:ℝ) ≥ 1 := by exact mod_cast hm
      have h_ineq : ((m:ℝ) + 1)^k ≤ (2*(m:ℝ))^k := by
        have hle : (m:ℝ) + 1 ≤ 2*(m:ℝ) := by linarith
        exact pow_le_pow_left₀ (by positivity) hle k
      calc
        (((m : ℝ) + 1) ^ k) / ((2:ℝ) ^ (m : ℝ))
            ≤ (2*(m:ℝ))^k / ((2:ℝ) ^ (m : ℝ)) := by gcongr
        _ = (2:ℝ)^k * (((m : ℝ) ^ k) / ((2:ℝ) ^ (m : ℝ))) := by
          rw [mul_pow]; ring
    have h_nonneg : ∀ᶠ (m : ℕ) in Filter.atTop, (0:ℝ) ≤ (((m : ℝ) + 1) ^ k) / ((2:ℝ) ^ (m : ℝ)) :=
        by
      filter_upwards [Filter.eventually_ge_atTop 0] with m _
      positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h_tendsto.const_mul ((2:ℝ)^k)) h_nonneg h_bound
  have h_event : ∀ᶠ (m : ℕ) in Filter.atTop, (((m : ℝ) + 1) ^ k) < c * ((2:ℝ) ^ (m : ℝ)) := by
    have := h_tendsto'.eventually (gt_mem_nhds hc)
    filter_upwards [this, Filter.eventually_ge_atTop 0] with m hm hm0
    have h_denom_pos : (0:ℝ) < (2:ℝ) ^ (m : ℝ) := by positivity
    rw [div_lt_iff₀ h_denom_pos] at hm
    exact hm
  exact h_event

lemma eventually_polylog_lt_linear (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ (N : ℕ) in Filter.atTop, ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) < c * (N : ℝ) := by
  have h_two_pow := eventually_poly_lt_two_pow k c hc
  rw [Filter.eventually_atTop] at h_two_pow ⊢
  obtain ⟨M, hM⟩ := h_two_pow
  refine ⟨2^M, fun N _hN => ?_⟩
  have hN_pos : N ≠ 0 := by
    intro h; rw [h] at _hN; simp at _hN
  set m := Nat.log 2 N with hm
  have h_pow_le : (2:ℕ)^m ≤ N := Nat.pow_log_le_self 2 hN_pos
  have hm_ge_M : M ≤ m := by
    by_contra h_lt
    have h_log_lt : Nat.log 2 N < M := by omega
    have h_lt' : N < 2^M := Nat.lt_pow_of_log_lt (by norm_num : 1 < 2) h_log_lt
    omega
  have h_ineq : (((m : ℝ) + 1) ^ k) < c * ((2:ℝ) ^ (m : ℝ)) := hM m hm_ge_M
  have h_cast : ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) = (((m : ℝ) + 1) ^ k) := by
    simp [hm]
  rw [h_cast]
  have h_pow_le_real : ((2:ℝ) ^ (m : ℝ)) ≤ (N : ℝ) := by
    simpa using mod_cast h_pow_le
  have h_mul : c * ((2:ℝ) ^ (m : ℝ)) ≤ c * (N : ℝ) :=
    mul_le_mul_of_nonneg_left h_pow_le_real (by linarith)
  linarith

/-! ### Main proofs for Direction 1 -/

/-- Legendre lower bound: v₂(N!) ≥ N − log₂ N − 1 for N ≥ 2. -/
private lemma v2_factorial_ge (N : ℕ) (_hN : 2 ≤ N) :
    N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) := by
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlegendre := @sub_one_mul_padicValNat_factorial 2 _ N
  have h2sub1 : (2:ℕ) - 1 = 1 := by omega
  rw [h2sub1, one_mul] at hlegendre
  rw [hlegendre]
  have hN_ne_zero : N ≠ 0 := by omega
  have hdigits_le : ∀ d ∈ Nat.digits 2 N, d ≤ 1 := by
    intro d hd
    have h := Nat.digits_lt_base (by norm_num : 1 < 2) hd
    omega
  have hsum_le_len : (Nat.digits 2 N).sum ≤ (Nat.digits 2 N).length :=
    list_sum_le_length_of_forall_le_one _ hdigits_le
  have hlen : (Nat.digits 2 N).length = Nat.log 2 N + 1 :=
    Nat.length_digits 2 N (by norm_num) hN_ne_zero
  rw [hlen] at hsum_le_len
  exact Nat.sub_le_sub_left hsum_le_len N

/-- The exponential tail: |e − 2 − Σ_{n=2}^N 1/n!| ≤ 2/(N+1)!. -/
private lemma exp_tail_bound (N : ℕ) (_hN : 2 ≤ N) :
    |Real.exp 1 - 2 - (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (Nat.factorial n : ℝ))| ≤
      2 / (Nat.factorial (N+1) : ℝ) := by
  have h_exp_series : HasSum (fun n : ℕ => (1 : ℝ) / (Nat.factorial n : ℝ)) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using h
  have h_summable := h_exp_series.summable
  have h_split := Summable.sum_add_tsum_nat_add (N+1) h_summable
  rw [h_exp_series.tsum_eq] at h_split
  have h_partial : (∑ n ∈ Finset.range (N+1), (1 : ℝ) / (Nat.factorial n : ℝ)) =
      2 + (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (Nat.factorial n : ℝ)) := by
    have h_disjoint : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      have hx2' := Finset.mem_Icc.mp hx2
      rcases hx1 with (rfl | rfl)
      · omega
      · omega
    have h_union : Finset.range (N+1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 N := by
      ext n; simp [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_union, Finset.sum_union h_disjoint]
    simp [Nat.factorial_zero, Nat.factorial_one]
    ring
  rw [h_partial] at h_split
  have h_tail_eq : Real.exp 1 - 2 - (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (Nat.factorial n : ℝ))
      = ∑' k, (1 : ℝ) / (Nat.factorial (k + (N+1)) : ℝ) := by linarith
  rw [h_tail_eq, abs_of_nonneg (tsum_nonneg (fun k => by positivity))]
  have h_tail_summable : Summable (fun k : ℕ => (1 : ℝ) / (Nat.factorial (k + (N+1)) : ℝ)) :=
    h_summable.comp_injective (fun a b h => by omega)
  have h_geo : Summable (fun k : ℕ => ((2:ℝ)⁻¹)^k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h_geo_summable : Summable (fun k : ℕ => (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k)) :=
    Summable.mul_left _ h_geo
  have h_bound : ∀ k : ℕ, (1 : ℝ) / (Nat.factorial (k + (N+1)) : ℝ) ≤
      (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k) := by
    intro k
    have h_fact := factorial_mul_two_pow_le N k
    have h_kn : k + (N+1) = N+1+k := by omega
    rw [h_kn]
    have h_pos1 : 0 < (Nat.factorial (N+1) : ℝ) := by positivity
    have h_pos2 : 0 < (Nat.factorial (N+1+k) : ℝ) := by positivity
    have h_pos_pow : 0 < (2:ℝ)^k := by positivity
    rw [show (1 : ℝ) / (Nat.factorial (N+1+k) : ℝ) = ((Nat.factorial (N+1+k) : ℝ)⁻¹) by simp,
      show (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k) =
        ((Nat.factorial (N+1) : ℝ)⁻¹) * (((2:ℝ)^k)⁻¹) by simp [div_eq_inv_mul, inv_pow],
      ← mul_inv]
    rw [inv_le_inv₀ h_pos2 (mul_pos h_pos1 h_pos_pow)]
    simpa [h_kn] using h_fact
  have h_tsum_le : ∑' k, (1 : ℝ) / (Nat.factorial (k + (N+1)) : ℝ) ≤
      ∑' k, (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k) :=
    Summable.tsum_le_tsum h_bound h_tail_summable h_geo_summable
  have h_geo_sum : ∑' k, (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k)
      = 2 / (Nat.factorial (N+1) : ℝ) := by
    calc
      ∑' k, (1 / (Nat.factorial (N+1) : ℝ)) * (((2:ℝ)⁻¹)^k)
          = (1 / (Nat.factorial (N+1) : ℝ)) * ∑' k, ((2:ℝ)⁻¹)^k := tsum_mul_left
      _ = (1 / (Nat.factorial (N+1) : ℝ)) * ((1 - (2:ℝ)⁻¹)⁻¹) := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = 2 / (Nat.factorial (N+1) : ℝ) := by
        have hNpos : (Nat.factorial (N+1) : ℝ) ≠ 0 := by positivity
        field_simp [hNpos]
        ring
  rw [h_geo_sum] at h_tsum_le
  exact h_tsum_le

/-- For N ≥ 10, the tail 2/(N+1)! < 2^{−v₂(N!)}. -/
private lemma tail_below_bit (N : ℕ) (_hN : 10 ≤ N) :
    2 / (Nat.factorial (N+1) : ℝ) < ((2:ℝ)⁻¹) ^ (padicValNat 2 (Nat.factorial N)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h_v2_le : padicValNat 2 (Nat.factorial N) ≤ N := padicValNat_factorial_le (p := 2) N
  have h_fact_gt : (2:ℕ)^(N+1) < Nat.factorial (N+1) := factorial_gt_two_pow_succ N (by omega)
  have h_fact_gt_real : ((2:ℝ)^(N+1)) < (Nat.factorial (N+1) : ℝ) := by exact mod_cast h_fact_gt
  have h_pos_fact : (0:ℝ) < (Nat.factorial (N+1) : ℝ) := by positivity
  have h_pos_pow : (0:ℝ) < (2:ℝ)^(N+1) := by positivity
  have h_one_div : 1 / (Nat.factorial (N+1) : ℝ) < 1 / ((2:ℝ)^(N+1)) :=
    (one_div_lt_one_div h_pos_fact h_pos_pow).mpr h_fact_gt_real
  have h1 : 2 / (Nat.factorial (N+1) : ℝ) < 2 / ((2:ℝ)^(N+1)) := by
    calc
      2 / (Nat.factorial (N+1) : ℝ) = 2 * (1 / (Nat.factorial (N+1) : ℝ)) := by ring
      _ < 2 * (1 / ((2:ℝ)^(N+1))) := mul_lt_mul_of_pos_left h_one_div (by norm_num)
      _ = 2 / ((2:ℝ)^(N+1)) := by ring
  have h2 : 2 / ((2:ℝ)^(N+1)) = ((2:ℝ)⁻¹)^N := by
    rw [div_eq_mul_inv, ← inv_pow, pow_succ]; ring
  rw [h2] at h1
  have h3 : ((2:ℝ)⁻¹)^N ≤ ((2:ℝ)⁻¹) ^ (padicValNat 2 (Nat.factorial N)) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) h_v2_le
  linarith

/-- **CORE OPEN LEMMA (Direction 1).**  The partial sum Σ_{n=2}^N 1/n! = A/N!
    (with A = Σ_{n=2}^N N!/n! ∈ ℕ) has at least c·N ones among its first v₂(N!)
    binary digits, for some absolute constant c > 0 and all large N.
    This is the hard analytic step: it requires showing that carries in the
    factorial series, summed in base 2, leave a positive linear density of 1s.

    Status: the unconditional facts `eNatSet_infinite` /
    `eNatSetZeros_infinite` give
    infinitely many 1s and 0s; the positive linear *density* asserted here
    remains open (it would follow from binary normality of e). -/
axiom factorial_partial_sum_linear_ones :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)

/-- From the core lemma, `eNatSet_superpolynomial` follows: v₂(N!) ≥ N − log₂ N − 1,
    so for large N, countUpTo eNatSet N ≥ countUpTo eNatSet (v₂(N!)) ≥ c·N,
    and c·N eventually exceeds (log₂ N + 1)^k for any fixed k. -/
theorem eNatSet_superpolynomial_of_factorial :
    ∀ k : ℕ, ∀ᶠ N in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo eNatSet N := by
  obtain ⟨c, hc, _hN⟩ := factorial_partial_sum_linear_ones
  intro k
  rw [Filter.eventually_atTop] at _hN ⊢
  obtain ⟨N₀, hN₀⟩ := _hN
  have h_asymp := eventually_polylog_lt_linear k c hc
  rw [Filter.eventually_atTop] at h_asymp
  obtain ⟨N₁, hN₁⟩ := h_asymp
  set N₂ := max N₀ N₁ with hN₂
  refine ⟨N₂, fun N _hN => ?_⟩
  have hN₀_le : N₀ ≤ N := le_trans (le_max_left _ _) _hN
  have hN₁_le : N₁ ≤ N := le_trans (le_max_right _ _) _hN
  have h_core : c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
      := hN₀ N hN₀_le
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h_v2_le_N : padicValNat 2 (Nat.factorial N) ≤ N := padicValNat_factorial_le (p := 2) N
  have h_count_mono : countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) ≤ countUpTo eNatSet N :=
    countUpTo_monotone h_v2_le_N
  have h_cN_le : c * (N : ℝ) ≤ (countUpTo eNatSet N : ℝ) := by
    have h_cast : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
        ≤ (countUpTo eNatSet N : ℝ) := by
      exact mod_cast h_count_mono
    linarith
  have h_polylog : ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) < c * (N : ℝ) := hN₁ N hN₁_le
  have h_goal_real : ((Nat.log 2 N + 1 : ℕ) ^ k : ℝ) < (countUpTo eNatSet N : ℝ) := by linarith
  exact mod_cast h_goal_real

/-! ### Conditional reduction: what the open axiom actually needs

The axiom `factorial_partial_sum_linear_ones` asserts a positive linear density of
1-bits among the first `v₂(N!)` digits of e−2.  The theorem below shows this follows
from *any* positive asymptotic density of 1-bits in the binary expansion of e−2
(using Legendre's formula `v₂(N!) = N − s₂(N) ≥ N − log₂ N − 1 ≥ N/2` eventually).
So the genuinely open part is exactly the density hypothesis — a weakening of
binary normality of e, which is unknown. -/

/-- Legendre's formula for `p = 2`: `v₂(N!) = N − s₂(N)`, `s₂` the binary digit sum. -/
private lemma padicValNat_two_factorial_eq (N : ℕ) :
    padicValNat 2 (Nat.factorial N) = N - (Nat.digits 2 N).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) N
  simpa using h

/-- The binary digit sum of `N` is at most `log₂ N + 1`. -/
private lemma digits_two_sum_le (N : ℕ) : (Nat.digits 2 N).sum ≤ Nat.log 2 N + 1 := by
  have hle : (Nat.digits 2 N).sum ≤ (Nat.digits 2 N).length :=
    list_sum_le_length_of_forall_le_one _ (fun d hd => by
      have hdlt := Nat.digits_lt_base (by norm_num : 1 < 2) hd; omega)
  by_cases _hN : N = 0
  · subst _hN; simp
  · rw [Nat.length_digits 2 N (by norm_num : 1 < 2) _hN] at hle
    exact hle

/-- `v₂(N!) ≥ N − log₂ N − 1`. -/
private lemma padicValNat_two_factorial_ge (N : ℕ) :
    N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) := by
  rw [padicValNat_two_factorial_eq]
  exact Nat.sub_le_sub_left (digits_two_sum_le N) N

/-- **Conditional form of the open axiom:** if the 1-bits of e−2 have any positive
asymptotic density (`c₀·N ≤ countUpTo eNatSet N` eventually), then
`factorial_partial_sum_linear_ones` holds with `c = c₀/2`. -/
theorem factorial_partial_sum_linear_ones_of_pos_density
    (h : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ (N : ℕ) in Filter.atTop, c₀ * (N : ℝ) ≤ (countUpTo eNatSet N : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
  obtain ⟨c₀, hc₀, hev⟩ := h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hpl := eventually_polylog_lt_linear 1 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hpl
  obtain ⟨M, hM⟩ := hpl
  refine ⟨c₀ / 2, by linarith, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (max M (2 * N₀)) 2, fun N _hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) _hN
  have hMN : max M (2 * N₀) ≤ N := le_trans (le_max_left _ _) _hN
  have hMN_M : M ≤ N := le_trans (le_max_left _ _) hMN
  have h2N₀ : 2 * N₀ ≤ N := le_trans (le_max_right _ _) hMN
  have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have h := hM N hMN_M
    simpa [div_eq_inv_mul, mul_comm] using h
  have hlog_le_N : Nat.log 2 N + 1 ≤ N := by
    have hlt := Nat.log_lt_self 2 (by omega : N ≠ 0)
    omega
  have hge : N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) :=
    padicValNat_two_factorial_ge N
  set v := padicValNat 2 (Nat.factorial N) with hv
  have hv_half : (N : ℝ) / 2 ≤ (v : ℝ) := by
    have h1 : ((N - (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (v : ℝ) := by exact mod_cast hge
    rw [Nat.cast_sub hlog_le_N] at h1
    linarith
  have hN₀v : N₀ ≤ v := by
    have hkey : (N₀ : ℝ) ≤ (N : ℝ) - ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
      have h2N₀' : (2 : ℝ) * (N₀ : ℝ) ≤ (N : ℝ) := by exact mod_cast h2N₀
      linarith [hlog]
    have h2 : N₀ ≤ N - (Nat.log 2 N + 1) := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hlog_le_N]
      exact hkey
    exact le_trans h2 hge
  have hcount := hN₀ v hN₀v
  have hineq : (c₀ / 2) * (N : ℝ) ≤ c₀ * (v : ℝ) := by
    have : (c₀ / 2) * (N : ℝ) = c₀ * ((N : ℝ) / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hv_half hc₀.le
  linarith [hcount, hineq]

/-! ### Carry structure of the factorial partial sums

The N-th partial sum of `e − 2 = Σ_{n≥2} 1/n!` is `(A N)/N!` with the integer
`A N = Σ_{n=2}^N N!/n!`.  These lemmas are the provable core of any carry
analysis: the low `2^k` bits of `A N` depend only on the last `2^k` terms of the
sum (all earlier terms `N!/n!` with `n + 2^k ≤ N` are divisible by `2^k`),
`A N ≡ N + 1 (mod 2)`, and the tail `e−2 − A N/N!` is positive and `< 2/(N+1)!`. -/

/-- Numerator of the N-th partial sum of the factorial series:
`∑_{n=2}^N 1/n! = (factorialPartialSumNum N)/N!`. -/
def factorialPartialSumNum (N : ℕ) : ℕ := ∑ n ∈ Finset.Icc 2 N, Nat.factorial N / Nat.factorial n

private lemma factorial_div_factorial_eq_prod_Ioc {n N : ℕ} (h : n ≤ N) :
    Nat.factorial N / Nat.factorial n = ∏ j ∈ Finset.Ioc n N, j := by
  induction N generalizing n with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ N ih =>
    rcases Nat.lt_or_ge n (N+1) with hn | hn
    · have hn' : n ≤ N := by omega
      rw [Nat.factorial_succ, Nat.mul_div_assoc (N+1) (Nat.factorial_dvd_factorial hn'),
        ih hn', Finset.prod_Ioc_succ_top hn' (fun j => j)]
      ring
    · have hn1 : n = N + 1 := by omega
      subst hn1
      rw [Finset.Ioc_self, Finset.prod_empty]
      exact Nat.div_self (Nat.factorial_pos _)

private lemma exists_two_pow_dvd_in_Ioc (n N k : ℕ) (h : n + 2^k ≤ N) :
    ∃ m ∈ Finset.Ioc n N, 2^k ∣ m := by
  have h2k : 0 < 2^k := by positivity
  have hdiv := Nat.div_add_mod n (2^k)
  have hmod := Nat.mod_lt n h2k
  have hle : 2^k * (n / 2^k) ≤ n := Nat.mul_div_le n (2^k)
  have hexp : 2^k * (n / 2^k + 1) = 2^k * (n / 2^k) + 2^k := by ring
  refine ⟨2^k * (n / 2^k + 1), ?_, dvd_mul_right _ _⟩
  rw [Finset.mem_Ioc]
  have h1 : n < 2^k * (n / 2^k + 1) := by rw [hexp]; nlinarith [hdiv, hmod]
  have h2 : 2^k * (n / 2^k + 1) ≤ N := by rw [hexp]; nlinarith [hdiv, hle, h]
  exact ⟨h1, h2⟩

/-- Among the factors of `N!/n! = (n+1)···N`, if the range has length `≥ 2^k`
then one factor is a multiple of `2^k`. -/
lemma two_pow_dvd_factorial_div {N n k : ℕ} (h : n + 2^k ≤ N) :
    2^k ∣ Nat.factorial N / Nat.factorial n := by
  have h2k : 0 < 2^k := by positivity
  rw [factorial_div_factorial_eq_prod_Ioc (by omega)]
  obtain ⟨m, hm, hdvd⟩ := exists_two_pow_dvd_in_Ioc n N k h
  exact hdvd.trans (Finset.dvd_prod_of_mem (fun j => j) hm)

/-- **Carry locality:** modulo `2^k`, the numerator `A N` equals the sum of only its
last `2^k` terms — every earlier term is divisible by `2^k`. -/
lemma factorialPartialSumNum_modEq_last_terms (N k : ℕ) (_hN : 2^k + 1 ≤ N) :
    factorialPartialSumNum N ≡
      ∑ n ∈ Finset.Icc (N - 2^k + 1) N, Nat.factorial N / Nat.factorial n [MOD 2^k] := by
  have h2k : 0 < 2^k := by positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ N - 2^k)
    (fun n => Nat.factorial N / Nat.factorial n)
  have hdvd : 2^k ∣ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ N - 2^k),
      Nat.factorial N / Nat.factorial n := by
    apply Finset.dvd_sum
    intro n hn
    rw [Finset.mem_filter] at hn
    exact two_pow_dvd_factorial_div (by omega : n + 2^k ≤ N)
  have hfilter : (Finset.Icc 2 N).filter (fun n => ¬ n ≤ N - 2^k) = Finset.Icc (N - 2^k + 1) N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, _hN'⟩, hgt⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
  have hA : factorialPartialSumNum N
      = (∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ N - 2^k), Nat.factorial N / Nat.factorial n)
        + ∑ n ∈ Finset.Icc (N - 2^k + 1) N, Nat.factorial N / Nat.factorial n := by
    have h1 : factorialPartialSumNum N = ∑ n ∈ Finset.Icc 2 N, Nat.factorial N / Nat.factorial n := rfl
    rw [h1, ← hsplit, hfilter]
  have hsub : factorialPartialSumNum N - ∑ n ∈ Finset.Icc (N - 2^k + 1) N, Nat.factorial N / Nat.factorial n
      = ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ N - 2^k), Nat.factorial N / Nat.factorial n := by
    omega
  refine Nat.ModEq.symm ?_
  rw [Nat.modEq_iff_dvd' (by omega : ∑ n ∈ Finset.Icc (N - 2^k + 1) N, Nat.factorial N / Nat.factorial n
      ≤ factorialPartialSumNum N)]
  rw [hsub]
  exact hdvd

/-- The parity of the numerator: `A N ≡ N + 1 (mod 2)` (the last two terms are
`N` and `1`; all earlier terms are even). -/
lemma factorialPartialSumNum_mod_two (N : ℕ) (_hN : 2 ≤ N) :
    factorialPartialSumNum N % 2 = (N + 1) % 2 := by
  rcases Nat.eq_or_lt_of_le _hN with rfl | hN3
  · unfold factorialPartialSumNum; norm_num
  have h := factorialPartialSumNum_modEq_last_terms N 1 (by rw [pow_one]; omega)
  have h2 : (2:ℕ)^1 = 2 := by norm_num
  rw [h2] at h
  have hIcc : Finset.Icc (N - 2 + 1) N = {N-1, N} := by
    have _hN' : N - 2 + 1 = N - 1 := by omega
    rw [_hN']
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro (rfl | rfl) <;> omega
  rw [hIcc] at h
  rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at h
  have h1 : Nat.factorial N / Nat.factorial (N-1) = N := by
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ N) with hN1 | hN1
    · subst hN1; norm_num
    · have hfac : Nat.factorial N = N * Nat.factorial (N-1) := by
        conv_lhs => rw [show N = (N-1)+1 by omega, Nat.factorial_succ]
        rw [show N - 1 + 1 = N by omega]
      rw [hfac, mul_comm]
      exact Nat.mul_div_cancel_left _ (Nat.factorial_pos _)
  have h2' : Nat.factorial N / Nat.factorial N = 1 := Nat.div_self (Nat.factorial_pos _)
  rw [h1, h2'] at h
  exact h

/-- **Term identity:** `N!/n! = descFactorial N (N−n)` for `n ≤ N` — the falling
factorial form of each summand of `A N`. -/
lemma factorial_div_factorial_eq_descFactorial {n N : ℕ} (h : n ≤ N) :
    Nat.factorial N / Nat.factorial n = Nat.descFactorial N (N - n) := by
  have hsub : N - (N - n) = n := by omega
  have hfac := Nat.factorial_mul_descFactorial (n := N) (k := N - n) (by omega : N - n ≤ N)
  rw [hsub] at hfac
  apply Nat.div_eq_of_eq_mul_right (Nat.factorial_pos n)
  exact hfac.symm

/-- **Exact descFactorial form:** `A N = ∑ j < N−1, descFactorial N j` — the
reindexing `n ↦ N−n` turns each factorial quotient into a falling factorial. -/
lemma factorialPartialSumNum_eq_sum_descFactorial {N : ℕ} (hN : 2 ≤ N) :
    factorialPartialSumNum N = ∑ j ∈ Finset.range (N - 1), Nat.descFactorial N j := by
  classical
  unfold factorialPartialSumNum
  apply Finset.sum_bij (fun n _ => N - n)
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_Icc] at ha₁ ha₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨N - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact factorial_div_factorial_eq_descFactorial (by omega : n ≤ N)

/-- **Mod-p vanishing:** for prime `p ≤ j`, `p ∣ descFactorial N j` — among the
`j` consecutive factors `N, N−1, …, N−j+1` one is a multiple of `p` (namely
`N − (N mod p) = p * (N / p)`). -/
lemma prime_dvd_descFactorial_of_le {N j p : ℕ} (hp : Nat.Prime p) (hpj : p ≤ j) :
    p ∣ Nat.descFactorial N j := by
  rw [Nat.descFactorial_eq_prod_range]
  have hi₀mem : N % p ∈ Finset.range j := by
    rw [Finset.mem_range]
    have hmod := Nat.mod_lt N hp.pos
    omega
  have hdvd_factor : p ∣ N - (N % p) := by
    have h := Nat.mod_add_div N p
    have hsub : N - (N % p) = p * (N / p) := by omega
    rw [hsub]
    exact dvd_mul_right _ _
  exact hdvd_factor.trans (Finset.dvd_prod_of_mem (fun i => N - i) hi₀mem)

/-- **Mod-p approximant lemma:** for prime `p`, the numerator `A N` modulo `p`
equals the sum of only its descFactorial terms with `j < p` — every term with
`j ≥ p` vanishes modulo `p`.  This is the prime analogue of the `2^k` carry
locality lemma `factorialPartialSumNum_modEq_last_terms`. -/
lemma factorialPartialSumNum_modEq_descFactorial_last {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N) :
    factorialPartialSumNum N ≡
      ∑ j ∈ Finset.range (min p (N - 1)), Nat.descFactorial N j [MOD p] := by
  classical
  rw [factorialPartialSumNum_eq_sum_descFactorial hN]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N - 1)) (fun j => j < p)
    (fun j => Nat.descFactorial N j)
  have hfilter_eq : (Finset.range (N - 1)).filter (fun j => j < p) =
      Finset.range (min p (N - 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hdvd : p ∣ ∑ j ∈ (Finset.range (N - 1)).filter (fun j => ¬ j < p),
      Nat.descFactorial N j := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases hj with ⟨hjrange, hjnlt⟩
    exact prime_dvd_descFactorial_of_le hp (by omega : p ≤ j)
  have hmod : (∑ j ∈ (Finset.range (N - 1)).filter (fun j => ¬ j < p),
      Nat.descFactorial N j) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr hdvd
  have hsum : (∑ j ∈ Finset.range (N - 1), Nat.descFactorial N j) =
      (∑ j ∈ Finset.range (min p (N - 1)), Nat.descFactorial N j) +
        ∑ j ∈ (Finset.range (N - 1)).filter (fun j => ¬ j < p), Nat.descFactorial N j := by
    rw [← hsplit, hfilter_eq]
  rw [hsum]
  have hrefl : (∑ j ∈ Finset.range (min p (N - 1)), Nat.descFactorial N j) ≡
      (∑ j ∈ Finset.range (min p (N - 1)), Nat.descFactorial N j) [MOD p] := Nat.ModEq.refl _
  simpa [add_zero] using hrefl.add hmod

lemma factorialPartialSumNum_cast (N : ℕ) :
    (factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ)
      = ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (Nat.factorial n : ℝ) := by
  rw [factorialPartialSumNum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have h_dvd : Nat.factorial n ∣ Nat.factorial N := Nat.factorial_dvd_factorial (by omega)
  have _hN : (Nat.factorial N : ℝ) ≠ 0 := by positivity
  have hn' : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hmul : (Nat.factorial N / Nat.factorial n) * Nat.factorial n = Nat.factorial N :=
    Nat.div_mul_cancel h_dvd
  rw [div_eq_div_iff _hN hn', ← Nat.cast_mul, hmul, one_mul]

private lemma hasSum_exp_series' :
    HasSum (fun n : ℕ => (1:ℝ)/(Nat.factorial n : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma factorial_tail_term_le (N k : ℕ) (_hN : 0 < N) :
    (1:ℝ)/(Nat.factorial (N+1+k) : ℝ)
      ≤ ((1:ℝ)/(N+1:ℝ))^k / (Nat.factorial (N+1) : ℝ) := by
  have hfact : (Nat.factorial (N+1) : ℝ) * ((N+1:ℝ)^k) ≤ (Nat.factorial (N+1+k) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (Nat.factorial (N+1+(k+1)) : ℝ)
          = ((N+1+k+1 : ℕ) : ℝ) * (Nat.factorial (N+1+k) : ℝ) := by
        rw [show N+1+(k+1) = (N+1+k)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [pow_succ, hstep]
      calc (Nat.factorial (N+1) : ℝ) * ((N+1:ℝ)^k * (N+1:ℝ))
          = ((Nat.factorial (N+1) : ℝ) * (N+1:ℝ)^k) * (N+1:ℝ) := by ring
        _ ≤ (Nat.factorial (N+1+k) : ℝ) * (N+1:ℝ) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ ((N+1+k+1 : ℕ) : ℝ) * (Nat.factorial (N+1+k) : ℝ) := by
            have hA : (0:ℝ) ≤ (Nat.factorial (N+1+k) : ℝ) := by positivity
            have hB : (N:ℝ)+1 ≤ ((N+1+k+1 : ℕ) : ℝ) := by
              push_cast; exact mod_cast (by omega : N+1 ≤ N+1+k+1)
            calc (Nat.factorial (N+1+k) : ℝ) * (N+1:ℝ)
                = (N+1:ℝ) * (Nat.factorial (N+1+k) : ℝ) := mul_comm _ _
              _ ≤ ((N+1+k+1 : ℕ) : ℝ) * (Nat.factorial (N+1+k) : ℝ) :=
                  mul_le_mul_of_nonneg_right hB hA
  have h2 : (0:ℝ) < (Nat.factorial (N+1) : ℝ) * (N+1:ℝ)^k := by positivity
  have h3 : (1:ℝ)/(Nat.factorial (N+1+k) : ℝ)
      ≤ 1/((Nat.factorial (N+1) : ℝ) * (N+1:ℝ)^k) :=
    one_div_le_one_div_of_le h2 hfact
  have h4 : 1/((Nat.factorial (N+1) : ℝ) * (N+1:ℝ)^k)
      = ((1:ℝ)/(N+1:ℝ))^k / (Nat.factorial (N+1) : ℝ) := by
    rw [div_pow, one_pow, div_div, mul_comm]
  rw [h4] at h3
  exact h3

set_option maxHeartbeats 800000 in
-- Increased heartbeat limit for computationally intensive proofs
private lemma factorial_tail_eq (N : ℕ) (_hN : 2 ≤ N) :
    Real.exp 1 - 2 - ∑ n ∈ Finset.Icc 2 N, (1:ℝ)/(Nat.factorial n : ℝ)
      = ∑' k, (1:ℝ)/(Nat.factorial (N+1+k) : ℝ) := by
  have hsum := hasSum_exp_series'
  have hs := Summable.sum_add_tsum_nat_add (N+1) hsum.summable
  rw [hsum.tsum_eq] at hs
  -- hs : Real.exp 1 = ∑ i ∈ range (N+1), 1/i! + ∑' i, 1/(i+(N+1))!
  have hrange : ∑ i ∈ Finset.range (N+1), (1:ℝ)/(Nat.factorial i : ℝ)
      = 2 + ∑ n ∈ Finset.Icc 2 N, (1:ℝ)/(Nat.factorial n : ℝ) := by
    rw [show Finset.range (N+1) = insert 0 (insert 1 (Finset.Icc 2 N)) from by
      ext i; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    norm_num; ring
  have htail : ∑' i, (1:ℝ)/(Nat.factorial (i+(N+1)) : ℝ)
      = ∑' k, (1:ℝ)/(Nat.factorial (N+1+k) : ℝ) :=
    tsum_congr (fun k => by rw [add_comm])
  linarith [hs, hrange, htail]

/-- The tail `e−2 − A N/N!` is positive and `< 2/(N+1)!`.  This is the bridge from
the integer numerator to the binary digits: multiplying by `2^{v₂(N!)}` makes
the tail `< 1`, so the low bits of `e−2` are controlled by `A N/N!`. -/
lemma factorial_tail_pos_lt (N : ℕ) (_hN : 2 ≤ N) :
    0 < Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ) ∧
    Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ)
      < 2 / (Nat.factorial (N+1) : ℝ) := by
  have hN0 : 0 < N := by omega
  rw [factorialPartialSumNum_cast N, factorial_tail_eq N _hN]
  have htsum : Summable (fun k : ℕ => (1:ℝ)/(Nat.factorial (N+1+k) : ℝ)) :=
    hasSum_exp_series'.summable.comp_injective (fun a b h => by omega)
  -- positivity: first tail term is positive, all terms nonnegative
  have hpos : 0 < ∑' k, (1:ℝ)/(Nat.factorial (N+1+k) : ℝ) := by
    have h0 : (0:ℝ) < (1:ℝ)/(Nat.factorial (N+1+0) : ℝ) := by positivity
    have hle : (1:ℝ)/(Nat.factorial (N+1+0) : ℝ)
        ≤ ∑' k, (1:ℝ)/(Nat.factorial (N+1+k) : ℝ) := by
      have := htsum.sum_le_tsum (Finset.range 1) (fun k _ => by positivity)
      simpa using this
    linarith
  -- upper bound via geometric comparison
  have hgeo : Summable (fun k : ℕ => ((1:ℝ)/(N+1:ℝ))^k / (Nat.factorial (N+1) : ℝ)) := by
    have h : Summable (fun k : ℕ => ((1:ℝ)/(N+1:ℝ))^k) :=
      summable_geometric_of_lt_one (by positivity) (by
        refine (div_lt_one ?_).mpr ?_ <;> push_cast <;> linarith [show (1:ℝ) < N from by exact_mod_cast _hN])
    exact h.mul_right _
  have hle : ∑' k, (1:ℝ)/(Nat.factorial (N+1+k) : ℝ)
      ≤ ∑' k, ((1:ℝ)/(N+1:ℝ))^k / (Nat.factorial (N+1) : ℝ) :=
    Summable.tsum_le_tsum (fun k => factorial_tail_term_le N k hN0) htsum hgeo
  have hgeo_sum : ∑' k, ((1:ℝ)/(N+1:ℝ))^k / (Nat.factorial (N+1) : ℝ)
      = 1 / ((N:ℝ) * (Nat.factorial N : ℝ)) := by
    rw [tsum_div_const, tsum_geometric_of_lt_one (by positivity)
      (by refine (div_lt_one ?_).mpr ?_ <;> push_cast <;> linarith [show (1:ℝ) < N from by exact_mod_cast _hN])]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hN0' : (N:ℝ) ≠ 0 := by positivity
    field_simp [hN0']
    push_cast
    ring
  rw [hgeo_sum] at hle
  have hfinal : 1 / ((N:ℝ) * (Nat.factorial N : ℝ)) < 2 / (Nat.factorial (N+1) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hfact : (0:ℝ) < (Nat.factorial N : ℝ) := by positivity
    have hN1 : (1:ℝ) < N := by exact_mod_cast _hN
    have hlt : ((N+1 : ℕ) : ℝ) < 2 * (N:ℝ) := by push_cast; linarith
    calc 1 * (((N+1 : ℕ) : ℝ) * (Nat.factorial N : ℝ))
        = ((N+1 : ℕ) : ℝ) * (Nat.factorial N : ℝ) := by ring
      _ < (2 * (N:ℝ)) * (Nat.factorial N : ℝ) := mul_lt_mul_of_pos_right hlt hfact
      _ = 2 * ((N:ℝ) * (Nat.factorial N : ℝ)) := by ring
  exact ⟨hpos, lt_of_le_of_lt hle hfinal⟩

/-! ### Bit agreement between `e−2` and its factorial partial sums

Write `v = v₂(N!)`, `A = A N/N!`, and `t = e−2 − A` (so `0 < t < 2^{-v}` by
`factorial_tail_pos_lt` + `tail_below_bit`).  For `1 ≤ k ≤ v`, the scaled tail
`S = 2^{k-1}·t` satisfies `0 < S < δ := 2^{k-1-v}`.  Hence, whenever the scaled
fractional part `fract(2^{k-1}·A)` stays away from the boundary `1/2` by more
than `δ` (and away from `1` by more than `δ` on the upper side), no carry reaches
bit `k` and the bits of `e−2` and `A` agree. -/

private lemma fract_add_of_lt {y s : ℝ} (h : Int.fract y + s < 1) (_hs0 : 0 ≤ s) :
    Int.fract (y + s) = Int.fract y + s := by
  have h1 : y + s = (Int.fract y + s) + (⌊y⌋ : ℤ) := by
    have hfl := Int.floor_add_fract y; push_cast; linarith
  rw [h1, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg y], h⟩

/-- The scaled fractional part of `e−2` is the scaled fractional part of the
partial sum plus the scaled tail, whenever no wraparound occurs. -/
private lemma fract_eMinusTwo_scaled {N k : ℕ} (_hN : 2 ≤ N)
    (hsum : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) < 1) :
    Int.fract ((2:ℝ)^(k-1) * (Real.exp 1 - 2))
      = Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
        + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
  have ht0 : 0 ≤ Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) :=
    (factorial_tail_pos_lt N _hN).1.le
  have h : Real.exp 1 - 2 = ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      + (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by ring
  nth_rw 1 [h]
  rw [mul_add]
  have h1 : (2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      = (Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
        + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
        + (⌊(2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ : ℤ) := by
    have hfl := Int.floor_add_fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
    linarith [hfl]
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self]
  have hS0 : 0 ≤ (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) :=
    mul_nonneg (by positivity) ht0
  refine ⟨?_, hsum⟩
  linarith [Int.fract_nonneg ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))), hS0]

/-- Tail bound in scaled form: `2^{k-1}·t < δ` with `δ = 2^{k-1-v}`. -/
private lemma scaled_tail_lt {N k : ℕ} (_hN : 10 ≤ N) (_hk : 1 ≤ k)
    (_hk2 : k ≤ padicValNat 2 (Nat.factorial N)) :
    (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      < (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N)) := by
  have htail := factorial_tail_pos_lt N (by omega)
  have htb := tail_below_bit N _hN
  have ht : Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)
      < ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) :=
    lt_trans htail.2 htb
  have hδ : (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))
      = (2:ℝ)^(k-1) * ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) := by
    rw [div_eq_mul_inv, ← inv_pow]
  rw [hδ]
  exact mul_lt_mul_of_pos_left ht (by positivity)

/-- **Bit agreement, lower side:** if `fract(2^{k-1}·A N/N!) < 1/2 − δ` (with
`δ = 2^{k-1-v₂(N!)}`), then bit `k` of `e−2` equals bit `k` of `A N/N!` — both `0`. -/
theorem bitR_eMinusTwo_eq_bitR_partialSum_fract_lt {N k : ℕ} (_hN : 10 ≤ N) (_hk : 1 ≤ k)
    (_hk2 : k ≤ padicValNat 2 (Nat.factorial N))
    (hf : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      < 1/2 - (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))) :
    bitR k (Real.exp 1 - 2)
      = bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
  have hS := scaled_tail_lt _hN _hk _hk2
  have hδ : (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))
      = (2:ℝ)^(k-1) * ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) := by
    rw [div_eq_mul_inv, ← inv_pow]
  rw [hδ] at hf hS
  have hδ0 : 0 ≤ (2:ℝ)^(k-1) * ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) := by positivity
  have hF0 : 0 ≤ Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))) :=
    Int.fract_nonneg _
  have hS0 : 0 < (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
    have := (factorial_tail_pos_lt N (by omega)).1
    positivity
  have hYsum : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) < 1 := by
    linarith [hf, hS]
  have hz := fract_eMinusTwo_scaled (N := N) (k := k) (by omega) hYsum
  rw [bitR_eq_floor_two_fract (by omega : 0 < k) (Real.exp 1 - 2),
    bitR_eq_floor_two_fract (by omega : 0 < k) ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)), hz]
  have hlt : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) < 1/2 := by
    linarith [hf, hS]
  have hltA : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))) < 1/2 := by
    linarith [hf, hδ0]
  rw [Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩,
    Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩]

/-- **Bit agreement, upper side:** if `1/2 + δ ≤ fract(2^{k-1}·A N/N!) < 1 − δ`,
then bit `k` of `e−2` equals bit `k` of `A N/N!` — both `1`. -/
theorem bitR_eMinusTwo_eq_bitR_partialSum_fract_ge {N k : ℕ} (_hN : 10 ≤ N) (_hk : 1 ≤ k)
    (_hk2 : k ≤ padicValNat 2 (Nat.factorial N))
    (hf1 : 1/2 + (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))
      ≤ Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))))
    (hf2 : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      < 1 - (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))) :
    bitR k (Real.exp 1 - 2)
      = bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
  have hS := scaled_tail_lt _hN _hk _hk2
  have hδ : (2:ℝ)^(k-1) / (2:ℝ)^(padicValNat 2 (Nat.factorial N))
      = (2:ℝ)^(k-1) * ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) := by
    rw [div_eq_mul_inv, ← inv_pow]
  rw [hδ] at hf1 hf2 hS
  have hδ0 : 0 ≤ (2:ℝ)^(k-1) * ((2:ℝ)⁻¹)^(padicValNat 2 (Nat.factorial N)) := by positivity
  have hF0 : 0 ≤ Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))) :=
    Int.fract_nonneg _
  have hS0 : 0 < (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
    have := (factorial_tail_pos_lt N (by omega)).1
    positivity
  have hYsum : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) < 1 := by
    linarith [hf2, hS]
  have hz := fract_eMinusTwo_scaled (N := N) (k := k) (by omega) hYsum
  rw [bitR_eq_floor_two_fract (by omega : 0 < k) (Real.exp 1 - 2),
    bitR_eq_floor_two_fract (by omega : 0 < k) ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)), hz]
  have hge : 1/2 ≤ Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
    linarith [hf1, hS0, hδ0]
  have hgeA : 1/2 ≤ Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))) := by
    linarith [hf1, hδ0]
  have hFlt : Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))) < 1 :=
    Int.fract_lt_one _
  have hfloor1 : ⌊2 * (Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      + (2:ℝ)^(k-1) * (Real.exp 1 - 2 - (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfloor2 : ⌊2 * Int.fract ((2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfloor1, hfloor2]

/-! ### The exact carry formula

For `j ≤ v = v₂(N!)`, the floor discrepancy `ε j = ⌊2^j(e−2)⌋ − ⌊2^j·A N/N!⌋` is `0`
or `1` (the tail contributes `2^j·t ∈ (0,1)`).  Hence bit `k` of `e−2` differs from
bit `k` of `A N/N!` by exactly `ε k − 2·ε (k−1)`, and the *total* number of 1s
among bits `1..v` differs by the telescoped amount `ε v − 2·ε 0 − Σ_{j=1}^{v-1} ε j`. -/

private lemma floor_add_of_nonneg {y s : ℝ} (_hs0 : 0 ≤ s) :
    ⌊y + s⌋ = ⌊y⌋ + ⌊Int.fract y + s⌋ := by
  have h : y + s = (⌊y⌋ : ℤ) + (Int.fract y + s) := by
    have hfl := Int.floor_add_fract y; push_cast; linarith
  rw [h, Int.floor_intCast_add]

/-- The floor discrepancy `ε j` is `0` or `1` for `j ≤ v₂(N!)`. -/
theorem floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one {N j : ℕ} (_hN : 10 ≤ N)
    (hj : j ≤ padicValNat 2 (Nat.factorial N)) :
    (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
        - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ = 0 ∨
     ⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
        - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ = 1) := by
  set A := (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) with hA
  set v := padicValNat 2 (Nat.factorial N) with hv
  have htail := factorial_tail_pos_lt N (by omega)
  have htb := tail_below_bit N _hN
  have ht : Real.exp 1 - 2 - A < ((2:ℝ)⁻¹)^v := lt_trans htail.2 htb
  have ht0 : 0 < Real.exp 1 - 2 - A := htail.1
  have hS0 : 0 < (2:ℝ)^j * (Real.exp 1 - 2 - A) := by positivity
  have hS1 : (2:ℝ)^j * (Real.exp 1 - 2 - A) < 1 := by
    have hpow : (2:ℝ)^j ≤ (2:ℝ)^v := pow_le_pow_right₀ (by norm_num) hj
    calc (2:ℝ)^j * (Real.exp 1 - 2 - A)
        < (2:ℝ)^j * ((2:ℝ)⁻¹)^v := mul_lt_mul_of_pos_left ht (by positivity)
      _ ≤ (2:ℝ)^v * ((2:ℝ)⁻¹)^v := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_pow]
  have hsplit : (2:ℝ)^j * (Real.exp 1 - 2)
      = (2:ℝ)^j * A + (2:ℝ)^j * (Real.exp 1 - 2 - A) := by ring
  rw [hsplit, floor_add_of_nonneg hS0.le]
  have hfl : ⌊Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A)⌋ = 0 ∨
      ⌊Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A)⌋ = 1 := by
    have h0 : (0:ℝ) ≤ Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A) := by
      linarith [Int.fract_nonneg ((2:ℝ)^j * A)]
    have h2 : Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A) < 2 := by
      linarith [Int.fract_lt_one ((2:ℝ)^j * A), hS1]
    have hf0 : (0:ℤ) ≤ ⌊Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A)⌋ :=
      Int.floor_nonneg.mpr h0
    have hf2 : ⌊Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A)⌋ < 2 :=
      Int.floor_lt.mpr (by push_cast; linarith)
    omega
  rcases hfl with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- **Exact carry formula:** bit `k` of `e−2` minus bit `k` of `A N/N!` equals the
floor discrepancy `ε k − 2·ε (k−1)`. -/
theorem bitR_eMinusTwo_sub_bitR_partialSum_eq_carry {N k : ℕ} :
    (bitR k (Real.exp 1 - 2) : ℤ)
      - bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      = (⌊(2:ℝ)^k * (Real.exp 1 - 2)⌋
          - ⌊(2:ℝ)^k * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)
        - 2 * (⌊(2:ℝ)^(k-1) * (Real.exp 1 - 2)⌋
          - ⌊(2:ℝ)^(k-1) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) := by
  rw [bitR, bitR]
  push_cast
  ring

/-- **Telescoping lemma** for the carry sequence: the sum of bit differences
`bitR k x − bitR k A` over `k ∈ [1,v]` equals `ε v − 2·ε 0 − Σ_{j ∈ [1,v-1]} ε j`. -/
private lemma sum_bitR_sub_eq_telescope {v : ℕ} (hv : 1 ≤ v) (x A : ℝ)
    (ε : ℕ → ℤ) (hε : ∀ j, ε j = ⌊(2:ℝ)^j * x⌋ - ⌊(2:ℝ)^j * A⌋) :
    ∑ k ∈ Finset.Icc 1 v, ((bitR k x : ℤ) - bitR k A)
      = (ε v - 2 * ε 0) - ∑ j ∈ Finset.Icc 1 (v-1), ε j := by
  have hbit : ∀ (k : ℕ) (y : ℝ), (bitR k y : ℤ) = ⌊(2:ℝ)^k * y⌋ - 2 * ⌊(2:ℝ)^(k-1) * y⌋ :=
    fun _ _ => rfl
  have key : ∀ k, (bitR k x : ℤ) - bitR k A = ε k - 2 * ε (k-1) := by
    intro k
    rw [hbit k x, hbit k A, hε k, hε (k-1)]
    ring
  induction v with
  | zero => omega
  | succ v ih =>
    have hIcc : Finset.Icc 1 (v+1) = insert (v+1) (Finset.Icc 1 v) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), key (v+1)]
    simp only [Nat.add_sub_cancel]
    by_cases hv0 : 1 ≤ v
    · rw [ih hv0]
      have hsplit : ∑ j ∈ Finset.Icc 1 v, ε j = ε v + ∑ j ∈ Finset.Icc 1 (v-1), ε j := by
        rw [show Finset.Icc 1 v = insert v (Finset.Icc 1 (v-1)) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
      rw [hsplit]
      ring
    · have hvz : v = 0 := by omega
      subst hvz
      simp

/-- **Telescoped count identity:** the number of 1-bits among positions `1..v`
(`v = v₂(N!)`) of `e−2` exceeds that of `A N/N!` by exactly
`ε v − 2·ε 0 − Σ_{j=1}^{v-1} ε j`, where each `ε j ∈ {0,1}` by
`floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one`. -/
theorem sum_bitR_eMinusTwo_eq_sum_bitR_partialSum_add_carries {N : ℕ} (_hN : 10 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)), (bitR k (Real.exp 1 - 2) : ℤ)
      = (∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
          (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ))
        + ((⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N)) * (Real.exp 1 - 2)⌋
            - ⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N))
              * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)
          - 2 * (⌊(2:ℝ)^(0:ℕ) * (Real.exp 1 - 2)⌋
            - ⌊(2:ℝ)^(0:ℕ) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋))
        - ∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
            (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
              - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) := by
  have hv1 : 1 ≤ padicValNat 2 (Nat.factorial N) :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero N)
      (Nat.dvd_factorial (by norm_num : 0 < 2) (by omega : 2 ≤ N))
  have h := sum_bitR_sub_eq_telescope hv1 (Real.exp 1 - 2)
    ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
    (fun j => ⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) (fun j => rfl)
  rw [Finset.sum_sub_distrib] at h
  linarith [h]

/-! ### From the axiom's counting function to the partial-sum bits

`countUpTo eNatSet v` is exactly the number of `k ∈ [1,v]` with `bitR k (e−2) = 1`.
Combining with the telescoped carry identity and `ε j ∈ {0,1}` (and `ε 0 = 0`) gives
`countUpTo eNatSet v ≥ (1-bits of A N/N! in [1,v]) − (v−1)`. -/

private lemma eMinusTwo_mem_Ico' : Real.exp 1 - 2 ∈ Set.Ico (0:ℝ) 1 := by
  have h_low : (0:ℝ) ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have h_high : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
  exact ⟨h_low, h_high⟩

/-- `countUpTo eNatSet v` equals the sum of the first `v` bits of `e−2`. -/
lemma countUpTo_eNatSet_eq_sum_bitR (v : ℕ) :
    (countUpTo eNatSet v : ℤ) = ∑ k ∈ Finset.Icc 1 v, (bitR k (Real.exp 1 - 2) : ℤ) := by
  have hx0 : (0:ℝ) ≤ Real.exp 1 - 2 := eMinusTwo_mem_Ico'.1
  have hx1 : Real.exp 1 - 2 < 1 := eMinusTwo_mem_Ico'.2
  rw [countUpTo, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _hk => ?_
  rw [Finset.mem_Icc] at _hk
  have hmem : (k ∈ eNatSet) = (bitR k (Real.exp 1 - 2) = 1) := by
    have hk0 : 0 < k := by omega
    simp only [eNatSet, Set.mem_ofPred_eq, hk0, true_and]
  rw [hmem]
  rcases bitR_mem_zero_one hx0 hx1 (by omega : 0 < k) with h | h <;> simp [h]

/-- The `ε 0` carry is zero: both `e−2` and the partial sum lie in `[0,1)`. -/
lemma floor_carry_zero (N : ℕ) (_hN : 2 ≤ N) :
    ⌊(2:ℝ)^(0:ℕ) * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^(0:ℕ) * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ = 0 := by
  have h1 : ⌊Real.exp 1 - 2⌋ = (0:ℤ) :=
    Int.floor_eq_zero_iff.mpr ⟨eMinusTwo_mem_Ico'.1, eMinusTwo_mem_Ico'.2⟩
  have hA0 : (0:ℝ) ≤ (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) := by positivity
  have hA1 : (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) < 1 := by
    have := (factorial_tail_pos_lt N _hN).1
    have hx1 : Real.exp 1 - 2 < 1 := eMinusTwo_mem_Ico'.2
    linarith
  have h2 : ⌊(factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)⌋ = (0:ℤ) :=
    Int.floor_eq_zero_iff.mpr ⟨hA0, hA1⟩
  simp [h1, h2]

/-- **Count lower bound:** for `v = v₂(N!)`, `N ≥ 10`, the number of 1-bits of `e−2`
in `[1,v]` is at least the number of 1-bits of `A N/N!` in `[1,v]` minus `v−1`
(the maximal carry correction). -/
theorem countUpTo_eNatSet_padicValNat_ge {N : ℕ} (_hN : 10 ≤ N) :
    ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
        (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ))
      - ((padicValNat 2 (Nat.factorial N) - 1 : ℕ) : ℤ))
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℤ) := by
  have h1 := countUpTo_eNatSet_eq_sum_bitR (padicValNat 2 (Nat.factorial N))
  have h2 := sum_bitR_eMinusTwo_eq_sum_bitR_partialSum_add_carries _hN
  have hε0 := floor_carry_zero N (by omega)
  have hε1 : ∀ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
      (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
        - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) ≤ 1 := by
    intro j hj
    have hjle : j ≤ padicValNat 2 (Nat.factorial N) := by
      rw [Finset.mem_Icc] at hj; omega
    rcases floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one _hN hjle with h | h <;>
      rw [h] <;> norm_num
  have hεv_le : (⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N)) * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N))
        * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) ≤ 1 := by
    rcases floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one _hN (le_refl _) with h | h <;>
      rw [h] <;> norm_num
  have hεv_ge : (0:ℤ) ≤ (⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N)) * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N))
        * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) := by
    rcases floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one _hN (le_refl _) with h | h <;>
      rw [h] <;> norm_num
  have hsum_le : ∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
      (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
        - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)
      ≤ ((padicValNat 2 (Nat.factorial N) - 1 : ℕ) : ℤ) := by
    calc ∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1), _
        ≤ ∑ _j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1), (1:ℤ) :=
          Finset.sum_le_sum hε1
      _ = ((Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1)).card : ℤ) := by simp
      _ = ((padicValNat 2 (Nat.factorial N) - 1 : ℕ) : ℤ) := by
          rw [Nat.card_Icc]; push_cast; omega
  rw [hε0] at h2
  rw [h1, h2]
  linarith [hεv_le, hεv_ge, hsum_le]

/-! ### Conditional reductions: what the open problem reduces to

Three provable reductions pin down exactly what remains open in
`factorial_partial_sum_linear_ones`:

1. **Modular form** (`bitR_div_eq_mod_two`, `sum_bitR_partialSum_eq_mod_two_sum`):
   for `1 ≤ k`, the k-th bit of a rational `a/b` is the mod-2 residue of the
   integer quotient `(a * 2^k)/b`.  Hence the partial-sum bit count is a purely
   modular-arithmetic quantity in `A N` and `N!`.
2. **Carry form** (`partialSum_bitSum_le_countUpTo_add_carrySum`,
   `factorial_partial_sum_linear_ones_of_partialSum_excess`): with `C(N)` the number
   of carries `ε j = 1` for `1 ≤ j < v₂(N!)`, the axiom follows from any positive
   linear excess `S_N(v) − C(N) ≥ c·v₂(N!)`.
3. **Counterexample shape** (`exists_partialSum_le_carries_add_of_not_linear_ones`):
   if the axiom fails, then for every `δ > 0` there are arbitrarily large `N` with
   `S_N(v₂(N!)) ≤ C(N) + δ·v₂(N!)` — a counterexample would force almost all
   partial-sum 1-bits to be cancelled by carries. -/

/-- Floor of a quotient of naturals equals the integer nat-division. -/
private lemma floor_natCast_div (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℝ)/(b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 : ((a / b : ℕ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := Nat.cast_div_le
  have hlt : a % b < b := Nat.mod_lt a hb
  have h2 : (a : ℝ)/(b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := by
    have hle : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by
      have hcast : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod a b).symm
      have hlt' : ((a % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hlt
      nlinarith
    exact (div_lt_iff₀ (by exact_mod_cast hb)).mpr hle
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- **Modular form of a binary bit:** for `k ≥ 1` and `b > 0`, the k-th bit of `a/b`
is the mod-2 residue of the integer quotient `(a * 2^k)/b`. -/
lemma bitR_div_eq_mod_two {a b k : ℕ} (hb : 0 < b) (_hk : 1 ≤ k) :
    bitR k ((a : ℝ)/(b : ℝ)) = (((a * 2^k)/b % 2 : ℕ) : ℤ) := by
  set q' := (a * 2^(k-1))/b with hq'
  set m := (a * 2^(k-1)) % b with hm
  have hmod : a * 2^(k-1) = b * q' + m := (Nat.div_add_mod _ _).symm
  have hmlt : m < b := Nat.mod_lt _ hb
  have hpow : a * 2^k = 2 * b * q' + 2 * m := by
    have h : 2^k = 2^(k-1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [h, ← mul_assoc, hmod]; ring
  have hq : (a * 2^k)/b = 2 * q' + (2 * m)/b := by
    rw [hpow, show 2 * b * q' + 2 * m = 2 * m + (2 * q') * b by ring]
    rw [Nat.add_mul_div_right _ _ hb, add_comm]
  have hs : (2 * m)/b < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hqmod : (a * 2^k)/b % 2 = (2 * m)/b := by
    rw [hq, Nat.add_mod, show (2 * q') % 2 = 0 by simp, zero_add,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs]
  have h1 : ⌊(2:ℝ)^k * ((a : ℝ)/(b : ℝ))⌋ = (((a * 2^k)/b : ℕ) : ℤ) := by
    rw [show (2:ℝ)^k * ((a : ℝ)/(b : ℝ)) = ((a * 2^k : ℕ) : ℝ)/(b : ℝ) by push_cast; ring]
    exact floor_natCast_div _ _ hb
  have h2 : ⌊(2:ℝ)^(k-1) * ((a : ℝ)/(b : ℝ))⌋ = (((a * 2^(k-1))/b : ℕ) : ℤ) := by
    rw [show (2:ℝ)^(k-1) * ((a : ℝ)/(b : ℝ)) = ((a * 2^(k-1) : ℕ) : ℝ)/(b : ℝ) by
      push_cast; ring]
    exact floor_natCast_div _ _ hb
  rw [bitR, h1, h2, ← hq', hqmod, hq]
  push_cast
  ring

/-- **Modular form of the partial-sum bit count:** the 1-bits of `A N/N!` in `[1,v]`
are exactly the mod-2 residues of the integer quotients `(A N * 2^k)/N!`. -/
lemma sum_bitR_partialSum_eq_mod_two_sum (N v : ℕ) :
    ∑ k ∈ Finset.Icc 1 v, (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)
      = ∑ k ∈ Finset.Icc 1 v, ((((factorialPartialSumNum N * 2^k)/Nat.factorial N) % 2 : ℕ) : ℤ) := by
  refine Finset.sum_congr rfl fun k _hk => ?_
  rw [Finset.mem_Icc] at _hk
  exact bitR_div_eq_mod_two (Nat.factorial_pos N) (by omega)

/-- **Carry-form count bound:** the partial-sum bit count `S_N(v)` exceeds
`countUpTo eNatSet v` by at most the number of carries `C(N) = Σ_{j=1}^{v-1} ε j`
(each `ε j ∈ {0,1}` for `j ≤ v₂(N!)`, `ε 0 = 0`, `ε v ≥ 0`). -/
lemma partialSum_bitSum_le_countUpTo_add_carrySum {N : ℕ} (_hN : 10 ≤ N) :
    (∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
        (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ))
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℤ)
        + ∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
            (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
              - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋) := by
  have h1 := countUpTo_eNatSet_eq_sum_bitR (padicValNat 2 (Nat.factorial N))
  have h2 := sum_bitR_eMinusTwo_eq_sum_bitR_partialSum_add_carries _hN
  have hε0 := floor_carry_zero N (by omega)
  have hεv : (0:ℤ) ≤ ⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N)) * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^(padicValNat 2 (Nat.factorial N))
        * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ := by
    rcases floor_two_pow_eMinusTwo_sub_partialSum_eq_zero_or_one _hN (le_refl _) with h | h <;>
      rw [h] <;> norm_num
  rw [hε0] at h2
  linarith [h1, h2, hεv]

/-- **Conditional reduction (carry form):** `factorial_partial_sum_linear_ones`
follows from any positive linear excess of partial-sum 1-bits over carries:
if eventually `c·v₂(N!) + C(N) ≤ S_N(v₂(N!))` with `c > 0`, the axiom holds with
constant `c/2` (using `v₂(N!) ≥ N − log₂ N − 1 ≥ N/2` eventually). -/
theorem factorial_partial_sum_linear_ones_of_partialSum_excess
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (padicValNat 2 (Nat.factorial N) : ℝ)
        + ((∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
              (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
                - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)) : ℝ)
        ≤ ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
              (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)) : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c' * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
  obtain ⟨c, hc, hev⟩ := h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hpl := eventually_polylog_lt_linear 1 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hpl
  obtain ⟨M, hM⟩ := hpl
  refine ⟨c / 2, by linarith, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (max M N₀) 10, fun N _hN => ?_⟩
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) _hN
  have hMN : max M N₀ ≤ N := le_trans (le_max_left _ _) _hN
  have hMle : M ≤ N := le_trans (le_max_left _ _) hMN
  have hN₀N : N₀ ≤ N := le_trans (le_max_right _ _) hMN
  have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have hh := hM N hMle
    simpa [div_eq_inv_mul, mul_comm] using hh
  have hlog_le_N : Nat.log 2 N + 1 ≤ N := by
    have hlt := Nat.log_lt_self 2 (by omega : N ≠ 0)
    omega
  have hge : N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) :=
    padicValNat_two_factorial_ge N
  have hv_half : (N : ℝ) / 2 ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
    have h1 : ((N - (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
      exact mod_cast hge
    rw [Nat.cast_sub hlog_le_N] at h1
    linarith
  have hpoint := partialSum_bitSum_le_countUpTo_add_carrySum hN10
  have hexcess := hN₀ N hN₀N
  have hreal : c * (padicValNat 2 (Nat.factorial N) : ℝ)
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    have h2 : ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
          (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)) : ℝ)
        ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
          + ((∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
              (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
                - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)) : ℝ) := by
      exact_mod_cast hpoint
    linarith
  have hfinal : (c / 2) * (N : ℝ)
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    have hEq : (c / 2) * (N : ℝ) = c * ((N : ℝ) / 2) := by ring
    rw [hEq]
    exact le_trans (mul_le_mul_of_nonneg_left hv_half hc.le) hreal
  exact hfinal

/-- **Counterexample shape:** if `factorial_partial_sum_linear_ones` fails, then for
every `δ > 0` there are arbitrarily large `N ≥ 10` with
`S_N(v₂(N!)) ≤ C(N) + δ·v₂(N!)`: a counterexample forces the partial-sum 1-bits in
`[1, v₂(N!)]` to be almost entirely cancelled by carries. -/
theorem exists_partialSum_le_carries_add_of_not_linear_ones
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ M : ℕ, ∃ N ≥ M, 10 ≤ N ∧
      ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
          (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)) : ℝ)
        ≤ ((∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
            (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
              - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)) : ℝ)
          + δ * (padicValNat 2 (Nat.factorial N) : ℝ) := by
  have hpl := eventually_polylog_lt_linear 1 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hpl
  obtain ⟨M₀, hM₀⟩ := hpl
  intro M
  have hc : 0 < δ / 4 := by positivity
  have hfail : ¬ ∀ᶠ (N : ℕ) in Filter.atTop,
      (δ / 4) * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) :=
    fun hev => h ⟨δ / 4, hc, hev⟩
  rw [Filter.eventually_atTop] at hfail
  push Not at hfail
  obtain ⟨N, hNge, hNlt⟩ := hfail (max M (max M₀ 10))
  have hN10 : 10 ≤ N := le_trans (le_trans (le_max_right M₀ 10) (le_max_right M (max M₀ 10))) hNge
  have hM₀N : M₀ ≤ N := le_trans (le_trans (le_max_left M₀ 10) (le_max_right M (max M₀ 10))) hNge
  have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have hh := hM₀ N hM₀N
    simpa [div_eq_inv_mul, mul_comm] using hh
  have hlog_le_N : Nat.log 2 N + 1 ≤ N := by
    have hlt := Nat.log_lt_self 2 (by omega : N ≠ 0)
    omega
  have hge : N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) :=
    padicValNat_two_factorial_ge N
  have hv_half : (N : ℝ) / 2 ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
    have h1 : ((N - (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
      exact mod_cast hge
    rw [Nat.cast_sub hlog_le_N] at h1
    linarith
  have hN2 : (N : ℝ) ≤ 2 * (padicValNat 2 (Nat.factorial N) : ℝ) := by linarith
  have hcN : (δ / 4) * (N : ℝ) ≤ δ * (padicValNat 2 (Nat.factorial N) : ℝ) := by
    have hle : (δ / 4) * (N : ℝ) ≤ (δ / 4) * (2 * (padicValNat 2 (Nat.factorial N) : ℝ)) :=
      mul_le_mul_of_nonneg_left hN2 (by positivity)
    linarith
  have hpoint := partialSum_bitSum_le_countUpTo_add_carrySum hN10
  have hreal : ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
        (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)) : ℝ)
      ≤ ((∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
          (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
            - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)) : ℝ)
        + (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    have h2 : ((∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
          (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ)) : ℝ)
        ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
          + ((∑ j ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N) - 1),
              (⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
                - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋)) : ℝ) := by
      exact_mod_cast hpoint
    linarith
  refine ⟨N, le_trans (le_max_left _ _) hNge, hN10, ?_⟩
  linarith [hreal, hNlt, hcN]

/-! ### Carry localization: the carries vanish identically

The tail `t = e−2 − A N/N!` is factorially small: `t·N! < 2/(N+1) < 1` for `N ≥ 2`.
For `j ≤ v₂(N!)`, writing `M = N!/2^j`, the scaled fractional part is a residue:
`fract(2^j·A N/N!) = (A N mod M)/M ≤ 1 − 1/M = 1 − 2^j/N!`, while `2^j·t < 2^j/N!`.
Hence `fract(2^j·A) + 2^j·t < 1` and the carry `ε j = ⌊2^j(e−2)⌋ − ⌊2^j·A⌋` is
**zero** for every `j ≤ v₂(N!)` (`floor_two_pow_eMinusTwo_sub_partialSum_eq_zero`).
Consequently bits `1..v₂(N!)` of `e−2` coincide with those of `A N/N!`
(`bitR_eMinusTwo_eq_bitR_partialSum`), and — combined with the modular form above —
the open axiom is *equivalent* to a purely modular statement about the integer
`A N` (`factorial_partial_sum_linear_ones_iff_modBitSum`). -/

/-- `Int.fract (a/M) = (a mod M)/M` for naturals. -/
private lemma fract_natCast_div (a M : ℕ) (hM : 0 < M) :
    Int.fract ((a : ℝ)/(M : ℝ)) = ((a % M : ℕ) : ℝ)/(M : ℝ) := by
  have hcast : (a : ℝ) = (M : ℝ) * ((a / M : ℕ) : ℝ) + ((a % M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a M).symm
  have hfl : ⌊(a : ℝ)/(M : ℝ)⌋ = ((a / M : ℕ) : ℤ) := floor_natCast_div a M hM
  have h : (a : ℝ)/(M : ℝ) - (((a / M : ℕ) : ℤ) : ℝ) = ((a % M : ℕ) : ℝ)/(M : ℝ) := by
    rw [hcast, add_div, mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')]
    have hcast2 : (((a / M : ℕ) : ℤ) : ℝ) = ((a / M : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast2]
    ring
  rw [Int.fract, hfl, h]

/-- For `j ≤ v₂(N!)`, `fract(2^j·A N/N!) = (A N mod (N!/2^j))/(N!/2^j)`: the scaled
fractional part is a residue of `A N` modulo `N!/2^j`. -/
lemma fract_two_pow_partialSum {N j : ℕ} (_hN : 2 ≤ N)
    (hj : j ≤ padicValNat 2 (Nat.factorial N)) :
    Int.fract ((2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)))
      = (((factorialPartialSumNum N % (Nat.factorial N / 2^j) : ℕ) : ℝ)
          /((Nat.factorial N / 2^j : ℕ) : ℝ)) := by
  have hdiv : 2^j ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) (Nat.factorial_ne_zero N)).mpr hj
  have hM : 0 < Nat.factorial N / 2^j :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdiv) (by positivity)
  have hkey : (2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))
      = ((factorialPartialSumNum N : ℝ)/((Nat.factorial N / 2^j : ℕ) : ℝ)) := by
    have hF : (Nat.factorial N : ℝ) = (2:ℝ)^j * ((Nat.factorial N / 2^j : ℕ) : ℝ) := by
      have h1 : (Nat.factorial N : ℝ) = ((2^j * (Nat.factorial N / 2^j) : ℕ) : ℝ) := by
        rw [Nat.mul_div_cancel' hdiv]
      rw [h1]; push_cast; ring
    rw [← mul_div_assoc, hF, mul_div_mul_left _ _ (by positivity : (0:ℝ) < (2:ℝ)^j).ne']
  rw [hkey]
  exact fract_natCast_div _ _ hM

/-- **The carries vanish:** for `N ≥ 2` and `j ≤ v₂(N!)`, the floor discrepancy
`ε j = ⌊2^j(e−2)⌋ − ⌊2^j·A N/N!⌋` is `0`.  The tail satisfies `t·N! < 2/(N+1) < 1`
while `fract(2^j·A) ≤ 1 − 2^j/N!`, so `fract(2^j·A) + 2^j·t < 1`. -/
theorem floor_two_pow_eMinusTwo_sub_partialSum_eq_zero {N j : ℕ} (_hN : 2 ≤ N)
    (hj : j ≤ padicValNat 2 (Nat.factorial N)) :
    ⌊(2:ℝ)^j * (Real.exp 1 - 2)⌋
      - ⌊(2:ℝ)^j * ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ))⌋ = 0 := by
  set A := (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) with hA
  have htail := factorial_tail_pos_lt N _hN
  have hdiv : 2^j ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) (Nat.factorial_ne_zero N)).mpr hj
  set M := Nat.factorial N / 2^j with hM
  have hMpos : 0 < M := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdiv) (by positivity)
  have h2M : (2:ℝ)^j * (M : ℝ) = (Nat.factorial N : ℝ) := by
    have h1 : (Nat.factorial N : ℝ) = ((2^j * M : ℕ) : ℝ) := by
      rw [hM, Nat.mul_div_cancel' hdiv]
    rw [h1]; push_cast; ring
  have h2jp : (0:ℝ) < (2:ℝ)^j := by positivity
  have h2j : (1:ℝ) ≤ (2:ℝ)^j := by
    calc (1:ℝ) = (2:ℝ)^(0:ℕ) := by norm_num
      _ ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (Nat.zero_le j)
  have htN : (Real.exp 1 - 2 - A) * (Nat.factorial N : ℝ) < 1 := by
    have h2 : (Real.exp 1 - 2 - A) * (Nat.factorial N : ℝ)
        < (2 / (Nat.factorial (N+1) : ℝ)) * (Nat.factorial N : ℝ) :=
      mul_lt_mul_of_pos_right htail.2 (by positivity)
    have h3 : (2 / (Nat.factorial (N+1) : ℝ)) * (Nat.factorial N : ℝ) = 2/(N+1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        div_mul_eq_mul_div,
        mul_div_mul_right _ _ (by positivity : (0:ℝ) < (Nat.factorial N : ℝ)).ne']
    rw [h3] at h2
    have _hN' : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast _hN
    have hdiv : 2/(N+1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < (N:ℝ)+1)]
      linarith
    linarith
  have hfract := fract_two_pow_partialSum _hN hj
  have hmod : factorialPartialSumNum N % M ≤ M - 1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ hMpos)
  have hfract_le : Int.fract ((2:ℝ)^j * A) ≤ 1 - 1/(M : ℝ) := by
    rw [hfract, ← hM, div_le_iff₀ (by exact_mod_cast hMpos)]
    have hcalc : (1 - 1/(M : ℝ)) * (M : ℝ) = (M : ℝ) - 1 := by
      field_simp [show (M : ℝ) ≠ 0 from by exact_mod_cast hMpos.ne']
    rw [hcalc]
    have hcast : ((factorialPartialSumNum N % M : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmod
    rw [Nat.cast_sub (Nat.one_le_of_lt hMpos)] at hcast
    push_cast at hcast
    linarith
  have htail_lt : (2:ℝ)^j * (Real.exp 1 - 2 - A) < 1/(M : ℝ) := by
    rw [lt_div_iff₀ (by exact_mod_cast hMpos)]
    calc (2:ℝ)^j * (Real.exp 1 - 2 - A) * (M : ℝ)
        = (Real.exp 1 - 2 - A) * ((2:ℝ)^j * (M : ℝ)) := by ring
      _ = (Real.exp 1 - 2 - A) * (Nat.factorial N : ℝ) := by rw [h2M]
      _ < 1 := htN
  have hsplit : (2:ℝ)^j * (Real.exp 1 - 2)
      = (2:ℝ)^j * A + (2:ℝ)^j * (Real.exp 1 - 2 - A) := by ring
  rw [hsplit, floor_add_of_nonneg (mul_nonneg (by positivity) htail.1.le)]
  have hsum_lt : Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A) < 1 := by
    linarith
  have hsum_ge : (0:ℝ) ≤ Int.fract ((2:ℝ)^j * A) + (2:ℝ)^j * (Real.exp 1 - 2 - A) :=
    add_nonneg (Int.fract_nonneg _) (mul_nonneg (by positivity) htail.1.le)
  rw [Int.floor_eq_zero_iff.mpr ⟨hsum_ge, hsum_lt⟩]
  ring

/-- **Bit agreement:** for `N ≥ 2` and `1 ≤ k ≤ v₂(N!)`, bit `k` of `e−2` equals
bit `k` of `A N/N!` (no carry reaches these positions). -/
theorem bitR_eMinusTwo_eq_bitR_partialSum {N k : ℕ} (_hN : 2 ≤ N) (_hk : 1 ≤ k)
    (_hk2 : k ≤ padicValNat 2 (Nat.factorial N)) :
    bitR k (Real.exp 1 - 2)
      = bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) := by
  have h := bitR_eMinusTwo_sub_bitR_partialSum_eq_carry (N := N) (k := k)
  rw [floor_two_pow_eMinusTwo_sub_partialSum_eq_zero _hN _hk2,
    floor_two_pow_eMinusTwo_sub_partialSum_eq_zero _hN
      (by omega : k - 1 ≤ padicValNat 2 (Nat.factorial N))] at h
  linarith

/-- **Exact count identity (carries vanish):** for `N ≥ 2`, the number of 1-bits of
`e−2` in `[1, v₂(N!)]` equals the partial-sum bit count `S_N(v₂(N!))`. -/
theorem countUpTo_eNatSet_eq_partialSum_bitSum {N : ℕ} (_hN : 2 ≤ N) :
    (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℤ)
      = ∑ k ∈ Finset.Icc 1 (padicValNat 2 (Nat.factorial N)),
          (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ) := by
  rw [countUpTo_eNatSet_eq_sum_bitR]
  refine Finset.sum_congr rfl fun k _hk => ?_
  rw [Finset.mem_Icc] at _hk
  rw [bitR_eMinusTwo_eq_bitR_partialSum _hN _hk.1 _hk.2]

/-- **Purely modular bit count** of the N-th partial sum: the sum of mod-2 residues
of the integer quotients `(A N * 2^k)/N!`. -/
def modBitSum (N v : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 v, ((factorialPartialSumNum N * 2^k)/Nat.factorial N) % 2

lemma partialSum_bitSum_eq_modBitSum {N : ℕ} (_hN : 2 ≤ N) (v : ℕ) :
    (∑ k ∈ Finset.Icc 1 v, (bitR k ((factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ)) : ℤ))
      = (modBitSum N v : ℤ) := by
  rw [sum_bitR_partialSum_eq_mod_two_sum N v]
  simp only [modBitSum]
  push_cast
  rfl

/-- **The open axiom is equivalent to a purely modular statement:** there is
`c > 0` such that eventually `c·v₂(N!) ≤ modBitSum N (v₂(N!))`, where `modBitSum`
depends only on the integer `A N = factorialPartialSumNum N`.
(Forward: `v₂(N!) ≤ N` and the count identity; backward: `v₂(N!) ≥ N/2` eventually.) -/
theorem factorial_partial_sum_linear_ones_iff_modBitSum :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
        c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ))
      ↔ (∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
        c * (padicValNat 2 (Nat.factorial N) : ℝ)
          ≤ (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ)) := by
  constructor
  · rintro ⟨c, hc, hev⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with N _hN hN2
    have hcount : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
        = (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
      have h1 := countUpTo_eNatSet_eq_partialSum_bitSum hN2
      have h2 := partialSum_bitSum_eq_modBitSum hN2 (padicValNat 2 (Nat.factorial N))
      exact_mod_cast (h1.trans h2)
    have hvN : (padicValNat 2 (Nat.factorial N) : ℝ) ≤ (N : ℝ) := by
      exact mod_cast padicValNat_factorial_le (p := 2) N
    have hcv : c * (padicValNat 2 (Nat.factorial N) : ℝ) ≤ c * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hvN hc.le
    linarith
  · rintro ⟨c, hc, hev⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    have hpl := eventually_polylog_lt_linear 1 (1 / 2 : ℝ) (by norm_num)
    rw [Filter.eventually_atTop] at hpl
    obtain ⟨M, hM⟩ := hpl
    refine ⟨c / 2, by linarith, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max M N₀) 2, fun N _hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) _hN
    have hMN : max M N₀ ≤ N := le_trans (le_max_left _ _) _hN
    have hMle : M ≤ N := le_trans (le_max_left _ _) hMN
    have hN₀N : N₀ ≤ N := le_trans (le_max_right _ _) hMN
    have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
      have hh := hM N hMle
      simpa [div_eq_inv_mul, mul_comm] using hh
    have hlog_le_N : Nat.log 2 N + 1 ≤ N := by
      have hlt := Nat.log_lt_self 2 (by omega : N ≠ 0)
      omega
    have hge : N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) :=
      padicValNat_two_factorial_ge N
    have hv_half : (N : ℝ) / 2 ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
      have h1 : ((N - (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
        exact mod_cast hge
      rw [Nat.cast_sub hlog_le_N] at h1
      linarith
    have hmod := hN₀ N hN₀N
    have hcount : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
        = (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
      have h1 := countUpTo_eNatSet_eq_partialSum_bitSum hN2
      have h2 := partialSum_bitSum_eq_modBitSum hN2 (padicValNat 2 (Nat.factorial N))
      exact_mod_cast (h1.trans h2)
    have hreal : c * (padicValNat 2 (Nat.factorial N) : ℝ)
        ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
      rw [hcount]; exact hmod
    have hfinal : (c / 2) * (N : ℝ)
        ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
      have hEq : (c / 2) * (N : ℝ) = c * ((N : ℝ) / 2) := by ring
      rw [hEq]
      exact le_trans (mul_le_mul_of_nonneg_left hv_half hc.le) hreal
    exact hfinal

/-- **Counterexample shape (modular form):** if the open axiom fails, then for every
`δ > 0` there are arbitrarily large `N ≥ 2` with
`modBitSum N (v₂(N!)) ≤ δ·v₂(N!)` — a purely modular statement about `A N`. -/
theorem exists_modBitSum_le_of_not_linear_ones
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ M : ℕ, ∃ N ≥ M, 2 ≤ N ∧
      (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ)
        ≤ δ * (padicValNat 2 (Nat.factorial N) : ℝ) := by
  have hpl := eventually_polylog_lt_linear 1 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hpl
  obtain ⟨M₀, hM₀⟩ := hpl
  intro M
  have hc : 0 < δ / 4 := by positivity
  have hfail : ¬ ∀ᶠ (N : ℕ) in Filter.atTop,
      (δ / 4) * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) :=
    fun hev => h ⟨δ / 4, hc, hev⟩
  rw [Filter.eventually_atTop] at hfail
  push Not at hfail
  obtain ⟨N, hNge, hNlt⟩ := hfail (max M (max M₀ 2))
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right M₀ 2) (le_max_right M (max M₀ 2))) hNge
  have hM₀N : M₀ ≤ N := le_trans (le_trans (le_max_left M₀ 2) (le_max_right M (max M₀ 2))) hNge
  have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have hh := hM₀ N hM₀N
    simpa [div_eq_inv_mul, mul_comm] using hh
  have hlog_le_N : Nat.log 2 N + 1 ≤ N := by
    have hlt := Nat.log_lt_self 2 (by omega : N ≠ 0)
    omega
  have hge : N - (Nat.log 2 N + 1) ≤ padicValNat 2 (Nat.factorial N) :=
    padicValNat_two_factorial_ge N
  have hv_half : (N : ℝ) / 2 ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
    have h1 : ((N - (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (padicValNat 2 (Nat.factorial N) : ℝ) := by
      exact mod_cast hge
    rw [Nat.cast_sub hlog_le_N] at h1
    linarith
  have hN2r : (N : ℝ) ≤ 2 * (padicValNat 2 (Nat.factorial N) : ℝ) := by linarith
  have hcN : (δ / 4) * (N : ℝ) ≤ δ * (padicValNat 2 (Nat.factorial N) : ℝ) := by
    have hle : (δ / 4) * (N : ℝ) ≤ (δ / 4) * (2 * (padicValNat 2 (Nat.factorial N) : ℝ)) :=
      mul_le_mul_of_nonneg_left hN2r (by positivity)
    linarith
  have hcount : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
      = (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    have h1 := countUpTo_eNatSet_eq_partialSum_bitSum hN2
    have h2 := partialSum_bitSum_eq_modBitSum hN2 (padicValNat 2 (Nat.factorial N))
    exact_mod_cast (h1.trans h2)
  refine ⟨N, le_trans (le_max_left _ _) hNge, hN2, ?_⟩
  rw [← hcount]
  linarith [hNlt, hcN]

/-! ### Verified computation: positive 1-bit density of e−2 up to bit 38

Since the carries vanish, `countUpTo eNatSet (v₂(N!)) = modBitSum N (v₂(N!))`, a
purely modular quantity.  We kernel-verify (`decide`) that for every `N ∈ [10,40]`,
`modBitSum N (v₂(N!)) ≥ (2/5)·v₂(N!)` — so the first `v₂(N!)` bits of `e−2` have
1-bit density at least `2/5`.  In particular `v₂(40!) = 38` and exactly 18 of the
first 38 bits of `e−2` are 1 (`countUpTo_eNatSet_38_eq_18`).

`v2fact N = N − s₂(N)` is the computable Legendre form of `v₂(N!)`
(`padicValNat_two_factorial_eq`), used because `padicValNat` itself does not
kernel-reduce. -/

/-- Computable Legendre form of `v₂(N!)`: `N` minus the binary digit sum of `N`. -/
def v2fact (N : ℕ) : ℕ := N - (Nat.digits 2 N).sum

lemma v2fact_eq_padicValNat (N : ℕ) : v2fact N = padicValNat 2 (Nat.factorial N) :=
  (padicValNat_two_factorial_eq N).symm

-- kernel evaluation of 31 large factorial/division computations; needs the raised limit
set_option maxHeartbeats 4000000 in
-- Increased heartbeat limit for computationally intensive proofs
/-- **Lean-verified density bound:** for every `N ∈ [10,40]`,
`2·v₂(N!) ≤ 5·modBitSum N (v₂(N!))`, i.e. 1-bit density `≥ 2/5`. -/
theorem modBitSum_verified_ge : ∀ N ∈ Finset.Icc 10 40,
    2 * v2fact N ≤ 5 * modBitSum N (v2fact N) := by
  decide

/-- **Verified consequence for e−2:** for every `N ∈ [10,40]`, the first
`v₂(N!)` bits of `e−2` contain at least `(2/5)·v₂(N!)` ones. -/
theorem countUpTo_eNatSet_verified_density {N : ℕ} (_hN : N ∈ Finset.Icc 10 40) :
    (2/5 : ℝ) * (padicValNat 2 (Nat.factorial N) : ℝ)
      ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) := by
  have hN2 : 2 ≤ N := by rw [Finset.mem_Icc] at _hN; omega
  have hv := v2fact_eq_padicValNat N
  have hdec := modBitSum_verified_ge N _hN
  rw [hv] at hdec
  have hdecR : (2:ℝ) * (padicValNat 2 (Nat.factorial N) : ℝ)
      ≤ 5 * (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    exact_mod_cast hdec
  have h1 := countUpTo_eNatSet_eq_partialSum_bitSum hN2
  have h2 := partialSum_bitSum_eq_modBitSum hN2 (padicValNat 2 (Nat.factorial N))
  have hgoal : (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ)
      = (modBitSum N (padicValNat 2 (Nat.factorial N)) : ℝ) := by
    exact_mod_cast (h1.trans h2)
  rw [hgoal]
  linarith

/-- **Headline verified fact:** `v₂(40!) = 38` and exactly 18 of the first 38
binary bits of `e−2` are 1 (Lean-checked). -/
theorem countUpTo_eNatSet_38_eq_18 : countUpTo eNatSet 38 = 18 := by
  have hv : padicValNat 2 (Nat.factorial 40) = 38 := by
    rw [← v2fact_eq_padicValNat]; decide
  have h1 := countUpTo_eNatSet_eq_partialSum_bitSum (N := 40) (by norm_num : 2 ≤ 40)
  rw [hv] at h1
  have h2 := partialSum_bitSum_eq_modBitSum (N := 40) (by norm_num : 2 ≤ 40) 38
  have h3 : (modBitSum 40 38 : ℤ) = 18 := by decide
  rw [h2, h3] at h1
  exact_mod_cast h1

/-! ### Structural layers: the `A N` recurrence, the π-side reduction, and
counterexample shapes

* `factorialPartialSumNum_succ`: `A (N+1) = (N+1)·A N + 1`, the standard recurrence
  for the factorial partial sums of `e`.  All modular properties of `A N`
  (`factorialPartialSumNum_modEq_last_terms`, the `modBitSum` reduction) can be
  studied through this recurrence.
* `piNatSet_superpolynomial_of_pos_density`: the π axiom follows from ANY positive
  linear density of 1-bits in the binary expansion of π−3.
* Named counterexample shapes for both axioms (`exists_countUpTo_eNatSet_lt_of_not_linear_ones`,
  `exists_countUpTo_piNatSet_le_of_not_superpolynomial`). -/

/-- **Recurrence for the partial-sum numerator:** `A (N+1) = (N+1)·A N + 1`, since
`(N+1)!/n! = (N+1)·(N!/n!)` for `n ≤ N` and the last term is `1`. -/
theorem factorialPartialSumNum_succ (N : ℕ) (_hN : 2 ≤ N) :
    factorialPartialSumNum (N+1) = (N+1) * factorialPartialSumNum N + 1 := by
  unfold factorialPartialSumNum
  have hsplit : Finset.Icc 2 (N+1) = insert (N+1) (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
  have hlast : Nat.factorial (N+1) / Nat.factorial (N+1) = 1 :=
    Nat.div_self (Nat.factorial_pos _)
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      Nat.factorial (N+1) / Nat.factorial n
        = (N+1) * (Nat.factorial N / Nat.factorial n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
  rw [hlast, Finset.sum_congr rfl hterm, Finset.mul_sum]
  omega

/-- The recurrence, modularly: `A (N+1) ≡ (N+1)·A N + 1 (mod 2^k)`. -/
theorem factorialPartialSumNum_modEq_succ (N k : ℕ) (_hN : 2 ≤ N) :
    factorialPartialSumNum (N+1) ≡ (N+1) * factorialPartialSumNum N + 1 [MOD 2^k] := by
  rw [factorialPartialSumNum_succ N _hN]

/-- **Conditional reduction for π:** `piNatSet_superpolynomial` follows from ANY
positive linear density of 1-bits in the binary expansion of π−3
(`c·N ≤ countUpTo piNatSet N` eventually), since `c·N` eventually exceeds every
power of `log₂ N + 1`.  So for π the open part is exactly that density hypothesis
(a weakening of binary normality of π, which is unknown). -/
theorem piNatSet_superpolynomial_of_pos_density
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo piNatSet N : ℝ)) :
    ∀ k : ℕ, ∀ᶠ (N : ℕ) in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo piNatSet N := by
  obtain ⟨c, hc, hev⟩ := h
  intro k
  have hpl := eventually_polylog_lt_linear k c hc
  filter_upwards [hpl, hev] with N h1 h2
  exact_mod_cast lt_of_lt_of_le h1 h2

/-- **Counterexample shape for the e axiom (count form):** if
`factorial_partial_sum_linear_ones` fails, then for every `c > 0` there are
arbitrarily large `N` with `countUpTo eNatSet (v₂(N!)) < c·N`. -/
theorem exists_countUpTo_eNatSet_lt_of_not_linear_ones
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ))
    (c : ℝ) (hc : 0 < c) :
    ∀ M : ℕ, ∃ N ≥ M,
      (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) < c * (N : ℝ) := by
  have hfail : ¬ ∀ᶠ (N : ℕ) in Filter.atTop,
      c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ) :=
    fun hev => h ⟨c, hc, hev⟩
  rw [Filter.eventually_atTop] at hfail
  push Not at hfail
  exact hfail

/-- **Counterexample shape for the π axiom:** if `piNatSet_superpolynomial` fails,
then some fixed power `k` satisfies `countUpTo piNatSet N ≤ (log₂ N + 1)^k` for
arbitrarily large `N`. -/
theorem exists_countUpTo_piNatSet_le_of_not_superpolynomial
    (h : ¬ ∀ k : ℕ, ∀ᶠ (N : ℕ) in Filter.atTop,
      (Nat.log 2 N + 1) ^ k < countUpTo piNatSet N) :
    ∃ k : ℕ, ∀ M : ℕ, ∃ N ≥ M, countUpTo piNatSet N ≤ (Nat.log 2 N + 1) ^ k := by
  push Not at h
  obtain ⟨k, _hk⟩ := h
  rw [Filter.frequently_atTop] at _hk
  exact ⟨k, _hk⟩

/-! ### Popcount form: the bit count is the digit sum of a single integer

Since `N! = 2^{v}·m` with `m = N!/2^v` (`v = v₂(N!)`), for `k ≤ v` the integer
quotient collapses: `(A N·2^k)/N! = (A N/m)/2^{v−k}` (`quot_collapse`).  Hence
`modBitSum N v = Σ_{k≤v} ((A N·2^k)/N!)%2` is the sum of the top `v` binary digits
of the single integer `q_N = A N/m = topBitsNum N`, which satisfies `q_N < 2^v`
(`topBitsNum_lt`, since `A N < N!`).  So
`modBitSum N (v₂(N!)) = (Nat.digits 2 (topBitsNum N)).sum` (`modBitSum_eq_digits_sum`),
and the open axiom is equivalent to a popcount statement
(`factorial_partial_sum_linear_ones_iff_digits_sum`). -/

/-- The integer whose top `v₂(N!)` binary digits are the first `v₂(N!)` bits of
`A N/N!` (equivalently of `e−2`): `q_N = A N / (N! / 2^{v₂(N!)})`. -/
def topBitsNum (N : ℕ) : ℕ :=
  factorialPartialSumNum N / (Nat.factorial N / 2^(padicValNat 2 (Nat.factorial N)))

/-- `topBitsNum N < 2^{v₂(N!)}`: follows from `A N < N!`. -/
lemma topBitsNum_lt (N : ℕ) (_hN : 2 ≤ N) :
    topBitsNum N < 2^(padicValNat 2 (Nat.factorial N)) := by
  have hAF : (factorialPartialSumNum N : ℝ)/(Nat.factorial N : ℝ) < 1 := by
    have htail := factorial_tail_pos_lt N _hN
    have h1 : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
    linarith
  have hAFn : factorialPartialSumNum N < Nat.factorial N := by
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < (Nat.factorial N : ℝ))).mp hAF
  have hdivp : 2^(padicValNat 2 (Nat.factorial N)) ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) (Nat.factorial_ne_zero N)).mpr
      (le_refl _)
  have hFm : Nat.factorial N
      = 2^(padicValNat 2 (Nat.factorial N)) * (Nat.factorial N / 2^(padicValNat 2 (Nat.factorial N))) :=
    (Nat.mul_div_cancel' hdivp).symm
  unfold topBitsNum
  have hkey : factorialPartialSumNum N
      < (Nat.factorial N / 2^(padicValNat 2 (Nat.factorial N)))
        * 2^(padicValNat 2 (Nat.factorial N)) := by
    rw [mul_comm, ← hFm]
    exact hAFn
  exact Nat.div_lt_of_lt_mul hkey

/-- Quotient collapse: for `k ≤ v₂(N!)`, with `m = N!/2^v`,
`(A N·2^k)/N! = (A N/m)/2^{v−k}` (nat divisions). -/
private lemma quot_collapse {N k : ℕ} (_hN : 2 ≤ N) (_hk : k ≤ padicValNat 2 (Nat.factorial N)) :
    (factorialPartialSumNum N * 2^k)/Nat.factorial N
      = (factorialPartialSumNum N / (Nat.factorial N / 2^(padicValNat 2 (Nat.factorial N))))
        / 2^(padicValNat 2 (Nat.factorial N) - k) := by
  set p := padicValNat 2 (Nat.factorial N) with hp
  have hdivk : 2^k ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) (Nat.factorial_ne_zero N)).mpr _hk
  have hdivp : 2^p ∣ Nat.factorial N :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) (Nat.factorial_ne_zero N)).mpr
      (le_refl p)
  set m := Nat.factorial N / 2^p with hm
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdivp) (by positivity)
  have hFm : Nat.factorial N = 2^p * m := (Nat.mul_div_cancel' hdivp).symm
  have h1 : (factorialPartialSumNum N * 2^k)/Nat.factorial N
      = factorialPartialSumNum N / (Nat.factorial N / 2^k) := by
    conv_lhs =>
      rw [show Nat.factorial N = 2^k * (Nat.factorial N / 2^k) from (Nat.mul_div_cancel' hdivk).symm]
    rw [mul_comm (factorialPartialSumNum N) (2^k), Nat.mul_div_mul_left _ _ (by positivity : 0 < 2^k)]
  have h2 : Nat.factorial N / 2^k = 2^(p-k) * m := by
    rw [hFm, mul_comm (2^p) m, Nat.mul_div_assoc m (Nat.pow_dvd_pow 2 _hk),
      Nat.pow_div _hk (by norm_num : 0 < 2)]
    ring
  set q := factorialPartialSumNum N / m with hqdef
  set s := factorialPartialSumNum N % m with hsdef
  have hAm : factorialPartialSumNum N = m * q + s := (Nat.div_add_mod _ _).symm
  have hs : s < m := Nat.mod_lt _ hmpos
  have hpk : 0 < 2^(p-k) := by positivity
  set t := q / 2^(p-k) with ht
  set r := q % 2^(p-k) with hr
  have hqeq : q = 2^(p-k) * t + r := (Nat.div_add_mod _ _).symm
  have hr2 : r < 2^(p-k) := Nat.mod_lt _ hpk
  have h3 : factorialPartialSumNum N / (2^(p-k) * m) = t := by
    rw [hAm, hqeq]
    have hnum : m * (2^(p-k) * t + r) + s = 2^(p-k) * m * t + (m * r + s) := by ring
    rw [hnum, show 2^(p-k) * m * t + (m * r + s) = (m * r + s) + t * (2^(p-k) * m) by ring]
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(p-k) * m),
      Nat.div_eq_of_lt (by nlinarith [hmpos, hs, hr2, hpk]), Nat.zero_add]
  calc (factorialPartialSumNum N * 2^k)/Nat.factorial N
      = factorialPartialSumNum N / (Nat.factorial N / 2^k) := h1
    _ = factorialPartialSumNum N / (2^(p-k) * m) := by rw [h2]
    _ = t := h3
    _ = (factorialPartialSumNum N / (Nat.factorial N / 2^p)) / 2^(p-k) := by
          rw [← hm, ← hqdef, ← ht]

/-- Binary digit sum as a bit sum: for `q < 2^v`, `(Nat.digits 2 q).sum` equals the
sum of the low `v` bits `(q/2^j)%2`. -/
private lemma digits_two_sum_eq (q v : ℕ) (hq : q < 2^v) :
    (Nat.digits 2 q).sum = ∑ j ∈ Finset.range v, (q / 2^j) % 2 := by
  induction v generalizing q with
  | zero =>
    have hq0 : q = 0 := Nat.lt_one_iff.mp hq
    subst hq0
    simp
  | succ v ih =>
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega), List.sum_cons,
        ih (q/2) (Nat.div_lt_of_lt_mul (by rw [pow_succ, mul_comm] at hq; exact hq)),
        Finset.sum_range_succ']
      have h0 : (q / 2^(0:ℕ)) % 2 = q % 2 := by simp
      have hsum : ∑ j ∈ Finset.range v, ((q/2)/2^j) % 2
          = ∑ j ∈ Finset.range v, (q/2^(j+1)) % 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
      rw [h0, hsum]
      omega

/-- **Popcount form:** the 1-bit count of `A N/N!` (hence of `e−2`) in
`[1, v₂(N!)]` equals the binary digit sum of the single integer `topBitsNum N`. -/
theorem modBitSum_eq_digits_sum (N : ℕ) (_hN : 2 ≤ N) :
    modBitSum N (padicValNat 2 (Nat.factorial N))
      = (Nat.digits 2 (topBitsNum N)).sum := by
  set p := padicValNat 2 (Nat.factorial N) with hp
  have hcoll : ∀ k ∈ Finset.Icc 1 p,
      ((factorialPartialSumNum N * 2^k)/Nat.factorial N) % 2
        = (topBitsNum N / 2^(p - k)) % 2 := by
    intro k _hk
    rw [Finset.mem_Icc] at _hk
    have h := quot_collapse _hN _hk.2
    rw [← hp] at h
    exact congrArg (· % 2) h
  rw [modBitSum, Finset.sum_congr rfl hcoll]
  have hIcc : Finset.Icc 1 p = (Finset.range p).image (fun j => p - j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_image]
    constructor
    · intro _hk; exact ⟨p - k, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun x hx y hy hxy => by
    rw [Finset.mem_coe, Finset.mem_range] at hx hy; omega)]
  have hsub : ∀ j ∈ Finset.range p, p - (p - j) = j := by
    intro j hj; rw [Finset.mem_range] at hj; omega
  rw [digits_two_sum_eq (topBitsNum N) p (topBitsNum_lt N _hN)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hsub j hj]

/-- **The open axiom in popcount form:** `factorial_partial_sum_linear_ones` holds
iff there is `c > 0` such that eventually
`c·v₂(N!) ≤ (Nat.digits 2 (topBitsNum N)).sum` — a statement about the binary digit
sum of the single integer `topBitsNum N < 2^{v₂(N!)}`. -/
theorem factorial_partial_sum_linear_ones_iff_digits_sum :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
        c * (N : ℝ) ≤ (countUpTo eNatSet (padicValNat 2 (Nat.factorial N)) : ℝ))
      ↔ (∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop,
        c * (padicValNat 2 (Nat.factorial N) : ℝ)
          ≤ ((Nat.digits 2 (topBitsNum N)).sum : ℝ)) := by
  rw [factorial_partial_sum_linear_ones_iff_modBitSum]
  constructor
  · rintro ⟨c, hc, hev⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with N _hN hN2
    rw [modBitSum_eq_digits_sum N hN2] at _hN
    exact _hN
  · rintro ⟨c, hc, hev⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with N _hN hN2
    rw [modBitSum_eq_digits_sum N hN2]
    exact _hN

/-- The 1-bit positions of e−2 have infinitely many distinct prime divisors.
    Follows from `eNatSet_superpolynomial_of_factorial` (which uses the core
    `factorial_partial_sum_linear_ones` axiom) via the P-smooth counting bound. -/
theorem eNatSetPrimeDivisorsInfinite :
    (eNatSetPrimeDivisors : Set ℕ).Infinite :=
  infinite_primeDivisors_of_superpolynomial eNatSet_superpolynomial_of_factorial


/-! ### Irrationality forbids eventual periodicity of the binary digits

If the binary digits of `x ∈ [0,1)` were eventually periodic with period `T`, the
tail of the binary series `∑ bitR (n+1) x · 2^{-(n+1)}` would be a geometric sum
with rational value, so `x` itself would be rational.  Contrapositive: an irrational
`x` has a non-eventually-periodic binary expansion. -/

/-- An irrational `x ∈ [0,1)` does not have eventually periodic binary digits:
no period `T > 0` and threshold `N` satisfy `bitR (n+T) x = bitR n x` for all
`n ≥ N`. -/
theorem not_eventuallyPeriodic_bitR_of_irrational {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : Irrational x) (T : ℕ) (hT : 0 < T) :
    ¬ ∃ N : ℕ, ∀ n, N ≤ n → bitR (n + T) x = bitR n x := by
  rintro ⟨N, hper⟩
  classical
  set r : ℝ := (2:ℝ)⁻¹ with hr
  set g : ℕ → ℝ := fun n => ((bitR (n+1) x : ℤ) : ℝ) * r^(n+1) with hg
  have hsum : HasSum g x := binary_expansion_hasSum hx0 hx1
  have hsumm : Summable g := hsum.summable
  have hrT : r^T < 1 :=
    pow_lt_one₀ (by rw [hr]; positivity) (by rw [hr]; norm_num) (by omega)
  -- eventual periodicity of the digits makes the weighted digits periodic up to r^T
  have hgper : ∀ n, N ≤ n → g (n + T) = r^T * g n := by
    intro n hn
    have hb : bitR (n + T + 1) x = bitR (n + 1) x := by
      rw [show n + T + 1 = (n+1) + T by omega]
      exact hper (n+1) (by omega)
    have hpow : r^(n+T+1) = r^(n+1) * r^T := by
      rw [show n + T + 1 = (n+1) + T by omega, pow_add]
    simp only [hg, hb, hpow]
    ring
  -- the tail beyond N+1 is a geometric tail: tail = firstT + r^T * tail
  have htail_summ : Summable (fun m => g (N+1+m)) :=
    hsumm.comp_injective (fun a b h => by omega)
  have hsplit := Summable.sum_add_tsum_nat_add T htail_summ
  have hshift : ∑' m, g (N+1+T+m) = r^T * ∑' m, g (N+1+m) := by
    have hfun : (fun m => g (N+1+T+m)) = (fun m => r^T * g (N+1+m)) := by
      ext m
      rw [show N+1+T+m = (N+1+m)+T by omega]
      exact hgper (N+1+m) (by omega)
    rw [hfun, tsum_mul_left]
  have htail_eq : ∑' m, g (N+1+m)
      = (∑ m ∈ Finset.range T, g (N+1+m)) / (1 - r^T) := by
    rw [eq_div_iff (by linarith : (1:ℝ) - r^T ≠ 0), mul_sub, mul_one,
      mul_comm (∑' m, g (N+1+m)) (r^T), ← hshift]
    have hsplit' : (∑ m ∈ Finset.range T, g (N+1+m)) + ∑' m, g (N+1+T+m)
        = ∑' m, g (N+1+m) := by
      simpa only [add_comm, add_left_comm, add_assoc] using hsplit
    linarith [hsplit']
  -- x is a finite (dyadic) head plus the tail
  have hx_split := Summable.sum_add_tsum_nat_add (N+1) hsumm
  rw [hsum.tsum_eq] at hx_split
  -- every term of the series is rational, hence so are the head, the tail, and x
  have hg_rat : ∀ n, ∃ q : ℚ, (q : ℝ) = g n := by
    intro n
    refine ⟨(bitR (n+1) x : ℚ) * ((2:ℚ)⁻¹)^(n+1), ?_⟩
    simp only [hg, hr]
    push_cast
    ring
  choose qs hqs using hg_rat
  have hqhead : ((∑ n ∈ Finset.range (N+1), qs n : ℚ) : ℝ)
      = ∑ n ∈ Finset.range (N+1), g n := by
    push_cast
    exact Finset.sum_congr rfl (fun n _ => hqs n)
  have hqfirst : ((∑ m ∈ Finset.range T, qs (N+1+m) : ℚ) : ℝ)
      = ∑ m ∈ Finset.range T, g (N+1+m) := by
    push_cast
    exact Finset.sum_congr rfl (fun m _ => hqs (N+1+m))
  have h_one_sub : ((1 - ((2:ℚ)⁻¹)^T : ℚ) : ℝ) = 1 - r^T := by
    push_cast; simp [hr]
  set qtail : ℚ := (∑ m ∈ Finset.range T, qs (N+1+m)) / (1 - ((2:ℚ)⁻¹)^T) with hqtail
  have hqtail : (qtail : ℝ) = ∑' m, g (N+1+m) := by
    rw [htail_eq, ← hqfirst, ← h_one_sub, hqtail]
    push_cast; ring
  have hqtail' : (qtail : ℝ) = ∑' m, g (m + (N+1)) := by
    rw [show (∑' m, g (m + (N+1))) = ∑' m, g (N+1+m) from
      tsum_congr (fun m => by rw [add_comm])]
    exact hqtail
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = x := by
    refine ⟨(∑ n ∈ Finset.range (N+1), qs n) + qtail, ?_⟩
    rw [← hx_split, ← hqhead, ← hqtail']
    push_cast; ring
  exact hx.ne_rat q hq.symm

/-- The nat set of 1-bits of e−2 is not eventually periodic (e is irrational). -/
theorem eNatSet_not_eventuallyPeriodic (T : ℕ) (hT : 0 < T) :
    ¬ ∃ N : ℕ, ∀ n, N ≤ n → (n ∈ eNatSet ↔ n + T ∈ eNatSet) := by
  rintro ⟨N, hper⟩
  have hirr : Irrational (Real.exp 1 - 2) := exp_one_irrational.sub_intCast 2
  have hx0 : (0:ℝ) ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have hx1 : Real.exp 1 - 2 < 1 := by linarith [exp_one_lt_three]
  apply not_eventuallyPeriodic_bitR_of_irrational hx0 hx1 hirr T hT
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hmem := hper n (le_of_max_le_left hn)
  have h1 : bitR n (Real.exp 1 - 2) = 1 ↔ bitR (n + T) (Real.exp 1 - 2) = 1 := by
    have h2 := hmem
    simp only [eNatSet, Set.mem_ofPred_eq, hn1, show 0 < n + T from by omega, true_and] at h2
    exact h2
  rcases bitR_mem_zero_one hx0 hx1 hn1 with h | h
  · rcases bitR_mem_zero_one hx0 hx1 (by omega : 0 < n + T) with hT0 | hT1
    · rw [h, hT0]
    · exact absurd (h1.mpr hT1) (by rw [h]; norm_num)
  · rw [h, h1.mp h]

/-- The nat set of 1-bits of π−3 is not eventually periodic (π is irrational). -/
theorem piNatSet_not_eventuallyPeriodic (T : ℕ) (hT : 0 < T) :
    ¬ ∃ N : ℕ, ∀ n, N ≤ n → (n ∈ piNatSet ↔ n + T ∈ piNatSet) := by
  rintro ⟨N, hper⟩
  have hirr : Irrational (Real.pi - 3) := irrational_pi.sub_intCast 3
  have hx0 : (0:ℝ) ≤ Real.pi - 3 := by linarith [three_lt_pi]
  have hx1 : Real.pi - 3 < 1 := by linarith [pi_lt_four]
  apply not_eventuallyPeriodic_bitR_of_irrational hx0 hx1 hirr T hT
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hmem := hper n (le_of_max_le_left hn)
  have h1 : bitR n (Real.pi - 3) = 1 ↔ bitR (n + T) (Real.pi - 3) = 1 := by
    rw [← mem_piNatSet_iff hn1, ← mem_piNatSet_iff (by omega : 0 < n + T)]
    exact hmem
  rcases bitR_mem_zero_one hx0 hx1 hn1 with h | h
  · rcases bitR_mem_zero_one hx0 hx1 (by omega : 0 < n + T) with hT0 | hT1
    · rw [h, hT0]
    · exact absurd (h1.mpr hT1) (by rw [h]; norm_num)
  · rw [h, h1.mp h]


-- Theorems establishing holarchic properties of specific kinds of nat sets

theorem set_of_all_nat_singletons_holarchic : holarchic set_of_all_nat_singletons := by
  unfold holarchic holonicInContext holonicallyIntersect whollyIntersect nested
         set_of_all_nat_singletons
  simp [Set.disjoint_iff, Set.eq_empty_iff_forall_notMem]
  grind


-- Lemmas to establish properties of the binary encoding and decoding of real numbers as
-- infinite subsets of ℕ

/- Basic lemmas about the weights -/

private lemma w_pos (k : ℕ) : 0 < w k := by
  rw [w]
  positivity

private lemma w_succ (k : ℕ) : w k = 2 * w (k + 1) := by
  simp only [w]
  rw [pow_succ]
  field_simp

private lemma summable_w : Summable w := by
  have h : Summable fun n => w n := by
    simpa only [w, one_div] using summable_geometric_two
  exact h


/- Auxiliary lemmas about infinite sums -/

private lemma tsum_congr' {f g : ℕ → ℝ} (hf : Summable f) (h : ∀ k, f k = g k) :
    ∑' k, f k = ∑' k, g k :=
  ((hf.hasSum.congr_fun fun k => (h k).symm).tsum_eq).symm

open Classical in private lemma tailSum_fun_summable (s : Set ℕ) (k : ℕ) :
    Summable fun m => if k ≤ m ∧ m ∈ s then w m else 0 := by
  refine Summable.of_norm_bounded summable_w fun m => ?_
  by_cases hC : k ≤ m ∧ m ∈ s
  · simp only [ite_eq_left hC, Real.norm_eq_abs]
    exact (abs_of_nonneg (w_pos m).le).le
  · simp only [ite_eq_right hC, norm_zero]
    exact (w_pos m).le

open Classical in private lemma rS_fun_summable (s : Set ℕ) :
    Summable fun m => if m ∈ s then w m else 0 := by
  refine Summable.of_norm_bounded summable_w fun m => ?_
  by_cases hC : m ∈ s
  · simp only [ite_eq_left hC, Real.norm_eq_abs]
    exact (abs_of_nonneg (w_pos m).le).le
  · simp only [ite_eq_right hC, norm_zero]
    exact (w_pos m).le

open Classical in private lemma tailSum_split (s : Set ℕ) (k : ℕ) :
    tailSum s k = tailSum s (k + 1) + if k ∈ s then w k else 0 := by
  have hF : Summable fun m => if k ≤ m ∧ m ∈ s then w m else 0 :=
    tailSum_fun_summable s k
  have hT : Summable fun m => if k + 1 ≤ m ∧ m ∈ s then w m else 0 :=
    tailSum_fun_summable s (k + 1)
  have hr : tailSum s (k + 1)
      = ∑' n, ite (n = k) 0 (if k ≤ n ∧ n ∈ s then w n else 0) := by
    rw [tailSum]
    refine tsum_congr' hT fun n => ?_
    by_cases hm : n = k
    · rw [hm]
      have hc : ¬(k + 1 ≤ k ∧ k ∈ s) := fun h => absurd h.1 (Nat.not_succ_le_self k)
      rw [ite_eq_right hc, ite_eq_left (rfl : k = k)]
    · by_cases hle : k ≤ n
      · have hsucc : k + 1 ≤ n := by omega
        by_cases hmem : n ∈ s
        · have hc1 : k + 1 ≤ n ∧ n ∈ s := ⟨hsucc, hmem⟩
          have hc2 : k ≤ n ∧ n ∈ s := ⟨hle, hmem⟩
          rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_right hm]
        · have hc1 : ¬(k + 1 ≤ n ∧ n ∈ s) := fun h => hmem h.2
          have hc2 : ¬(k ≤ n ∧ n ∈ s) := fun h => hmem h.2
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hm]
      · have hc1 : ¬(k + 1 ≤ n ∧ n ∈ s) :=
          fun h => hle ((Nat.le_succ k).trans h.1)
        have hc2 : ¬(k ≤ n ∧ n ∈ s) := fun h => hle h.1
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hm]
  rw [hr, tailSum, Summable.tsum_eq_add_tsum_ite hF k]
  by_cases hmem : k ∈ s
  · have hc : k ≤ k ∧ k ∈ s := ⟨Nat.le_refl k, hmem⟩
    rw [ite_eq_left hc, ite_eq_left hmem]
    ac_rfl
  · have hc : ¬(k ≤ k ∧ k ∈ s) := fun h => hmem h.2
    rw [ite_eq_right hc, ite_eq_right hmem]
    ac_rfl


/- Infinite subsets of `ℕ` are unbounded -/

private lemma exists_lt_mem {s : Set ℕ} (hs : s.Infinite) (k : ℕ) :
    ∃ m, k < m ∧ m ∈ s := by
  by_contra hcon
  have hbound : ∀ m ∈ s, m ≤ k := by
    intro m hm
    by_contra hm'
    exact hcon ⟨m, by omega, hm⟩
  refine hs ((Finset.finite_toSet (Finset.range (k + 1))).subset ?_)
  intro m hms
  exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hbound m hms)))


/- Sign facts about the tails -/

open Classical in private lemma tailSum_pos (s : Set ℕ) (hs : s.Infinite) (k : ℕ) :
    0 < tailSum s (k + 1) := by
  obtain ⟨m, hlt, hms⟩ := exists_lt_mem hs k
  have hF : Summable fun i => if k + 1 ≤ i ∧ i ∈ s then w i else 0 :=
    tailSum_fun_summable s (k + 1)
  have hle : (Finset.sum ({m} : Finset ℕ)
      fun i => if k + 1 ≤ i ∧ i ∈ s then w i else 0) ≤ tailSum s (k + 1) :=
    Summable.sum_le_tsum {m} (fun i _ => by
      by_cases hC : k + 1 ≤ i ∧ i ∈ s
      · simp only [ite_eq_left hC]
        exact (w_pos i).le
      · simp only [ite_eq_right hC]
        exact le_rfl) hF
  rw [Finset.sum_singleton] at hle
  have hc : k + 1 ≤ m ∧ m ∈ s := ⟨Nat.succ_le_of_lt hlt, hms⟩
  rw [ite_eq_left hc] at hle
  exact lt_of_lt_of_le (w_pos m) hle

open Classical in private lemma tailSum_le_w (s : Set ℕ) (k : ℕ) : tailSum s (k + 1) ≤ w k := by
  have hF : Summable fun m => if k + 1 ≤ m ∧ m ∈ s then w m else 0 :=
    tailSum_fun_summable s (k + 1)
  have hG : Summable fun m => if k + 1 ≤ m then w m else 0 := by
    refine Summable.of_norm_bounded summable_w fun m => ?_
    by_cases hC : k + 1 ≤ m
    · simp only [ite_eq_left hC, Real.norm_eq_abs]
      exact (abs_of_nonneg (w_pos m).le).le
    · simp only [ite_eq_right hC, norm_zero]
      exact (w_pos m).le
  have h1 : tailSum s (k + 1)
      ≤ ∑' m, if k + 1 ≤ m then w m else 0 := by
    rw [tailSum]
    exact Summable.tsum_le_tsum (fun m => by
      by_cases hC : k + 1 ≤ m ∧ m ∈ s
      · simp only [ite_eq_left hC.1, ite_eq_left hC]
        exact le_rfl
      · by_cases hD : k + 1 ≤ m
        · simp only [ite_eq_left hD, ite_eq_right hC]
          exact (w_pos m).le
        · simp only [ite_eq_right hD, ite_eq_right hC]
          exact le_rfl) hF hG
  calc tailSum s (k + 1)
      ≤ ∑' m, if k + 1 ≤ m then w m else 0 := h1
    _ = 2 * w (k + 1) := by
        simpa only [w] using tsum_geometric_inv_two_ge (k + 1)
    _ = w k := (w_succ k).symm


/-! The lazy expansion of a value `realToInfiniteNatSet s` recovers `s` -/

open Classical in private lemma lazyRes_tail {s : Set ℕ} (hs : s.Infinite) :
    ∀ k, lazyRes (rS s) k = tailSum s k := by
  intro k
  induction k with
  | zero =>
    change rS s = tailSum s 0
    have hB : Summable fun m => if m ∈ s then w m else 0 := rS_fun_summable s
    rw [rS, tailSum]
    refine tsum_congr' hB fun m => ?_
    by_cases hmem : m ∈ s
    · have hc : 0 ≤ m ∧ m ∈ s := ⟨Nat.zero_le m, hmem⟩
      rw [ite_eq_left hmem, ite_eq_left hc]
    · have hc : ¬(0 ≤ m ∧ m ∈ s) := fun h => hmem h.2
      rw [ite_eq_right hmem, ite_eq_right hc]
  | succ k ih =>
    simp only [lazyRes]
    rw [ih]
    by_cases hmem : k ∈ s
    · have hsp := tailSum_split s k
      rw [ite_eq_left hmem] at hsp
      have hpos := tailSum_pos s hs k
      rw [hsp, ite_eq_left (by linarith : tailSum s (k + 1) + w k > w k)]
      linarith
    · have hsp := tailSum_split s k
      rw [ite_eq_right hmem, add_zero] at hsp
      have hle := tailSum_le_w s k
      rw [ite_eq_right (by
        show ¬(tailSum s k > w k)
        rw [hsp]
        linarith)]
      exact hsp

open Classical in private lemma mem_rInv_iff {s : Set ℕ} (hs : s.Infinite) (k : ℕ) :
    k ∈ realToInfiniteNatSet (rS s) ↔ k ∈ s := by
  have hpos := tailSum_pos s hs k
  by_cases hmem : k ∈ s
  · have hsp := tailSum_split s k
    rw [ite_eq_left hmem] at hsp
    change lazyRes (rS s) k > w k ↔ k ∈ s
    rw [lazyRes_tail hs k, hsp]
    exact ⟨fun _ => hmem, fun _ => by linarith⟩
  · have hsp := tailSum_split s k
    rw [ite_eq_right hmem, add_zero] at hsp
    have hle := tailSum_le_w s k
    change lazyRes (rS s) k > w k ↔ k ∈ s
    rw [lazyRes_tail hs k, hsp]
    exact ⟨fun hcon => absurd (lt_of_lt_of_le hcon hle) (lt_irrefl (w k)),
      fun hcon => absurd hcon hmem⟩


-- Theorems regarding the binary encoding and decoding of real numbers as infinite subsets of ℕ

/-- The explicit inverse of infiniteNatSetToReal is a left inverse -/
theorem rInv_r (s : two_omega) : realToInfiniteNatSet (infiniteNatSetToReal s) = (s : Set ℕ) := by
  ext k
  exact mem_rInv_iff s.2 k

open Classical in
/-- **Bridge lemma (lazy = standard for irrationals).** For irrational
`x ∈ [0,1)`, the lazy nat set `realToInfiniteNatSet x` coincides with the
standard 1-bit positions: `m ∈ realToInfiniteNatSet x ↔ bitR m x = 1`.
Lazy and standard binary expansions differ only at dyadic rationals (where a
residual tie `lazyRes x k = w k` occurs); irrationality rules ties out.
This connects bitR-based certificates to the lazy-encoding spectrum
`primeSpectrumOfReal` for arbitrary irrational `x`. -/
theorem mem_realToInfiniteNatSet_iff_bitR_of_irrational {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hirr : Irrational x) {m : ℕ} (hm : 0 < m) :
    m ∈ realToInfiniteNatSet x ↔ bitR m x = 1 := by
  let s : Set ℕ := {m | 0 < m ∧ bitR m x = 1}
  let g : ℕ → ℝ := fun m => if 0 < m ∧ bitR m x = 1 then w m else 0
  have hs_inf : s.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨n, hn, hbit⟩ := irrational_exists_bitR_eq_one_gt hirr a
    have hnpos : 0 < n := by omega
    exact ⟨n, by simp [s, hnpos, hbit], hn⟩
  have hg_eq : ∀ m : ℕ, g m = ((bitR m x : ℤ) : ℝ) * w m := by
    intro m
    by_cases hm0 : m = 0
    · subst m
      simp [g, bitR_zero_eq_zero hx0 hx1]
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      rcases bitR_mem_zero_one hx0 hx1 hm with (h0 | h1)
      · simp [g, hm, h0]
      · simp [g, hm, h1]
  have hhas_g_succ : HasSum (fun n : ℕ => g (n + 1)) x := by
    simpa [hg_eq, w] using binary_expansion_hasSum hx0 hx1
  have hg0 : g 0 = 0 := by simp [g]
  have hhas_g : HasSum g x := by
    have h := (hasSum_nat_add_iff 1).mp hhas_g_succ
    simpa [hg0] using h
  have hx_eq : x = rS s := by
    rw [rS, ← hhas_g.tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases h : 0 < n ∧ bitR n x = 1
    · simp [g, s, h]
    · simp [g, s, h]
  have hmem : m ∈ realToInfiniteNatSet x ↔ m ∈ s := by
    rw [hx_eq]
    exact mem_rInv_iff hs_inf m
  rw [hmem]
  simp [s, hm]

/-- Invertibility: realToInfiniteNatSet is injective on two_omega. -/
theorem r_injective : Function.Injective infiniteNatSetToReal := by
  intro a b hab
  refine Subtype.ext ?_
  rw [← rInv_r a, ← rInv_r b, hab]

/-- The inverse of realToInfiniteNatSet, as an explicit function on the image
    range infiniteNatSetToReal. -/
private noncomputable def rInvFun : ↥(Set.range infiniteNatSetToReal) → two_omega := fun x =>
  ⟨realToInfiniteNatSet (x : ℝ), by
    obtain ⟨s, hs⟩ := Set.mem_range.mp x.2
    rw [← hs, rInv_r s]
    exact s.2⟩

/-- The inverse composed with infiniteNatSetToReal is the identity on the
    image of infiniteNatSetToReal. -/
theorem r_rInvFun (x : ↥(Set.range infiniteNatSetToReal)) :
    infiniteNatSetToReal (rInvFun x) = (x : ℝ) := by
  obtain ⟨s, hs⟩ := Set.mem_range.mp x.2
  have hfun : rInvFun x = s := by
    refine Subtype.ext ?_
    change realToInfiniteNatSet ((x : ℝ)) = (s : Set ℕ)
    rw [← hs]
    exact rInv_r s
  rw [hfun]
  exact hs

/-- The coding map infiniteNatSetToReal, bundled with its explicit inverse
    realToInfiniteNatSet, as an equivalence between two_omega and its image
    in `ℝ`. -/
private noncomputable def rEquiv : two_omega ≃ ↥(Set.range infiniteNatSetToReal) where
  toFun s := ⟨infiniteNatSetToReal s, Set.mem_range_self s⟩
  invFun := rInvFun
  left_inv s := by
    refine Subtype.ext ?_
    change realToInfiniteNatSet ((⟨infiniteNatSetToReal s, Set.mem_range_self s⟩ :
      ↥(Set.range infiniteNatSetToReal)) : ℝ) = (s : Set ℕ)
    exact rInv_r s
  right_inv x := Subtype.ext (r_rInvFun x)

@[simp]
theorem rEquiv_symm_apply (s : two_omega) : (rEquiv.symm) (rEquiv s) = s :=
  rEquiv.left_inv s

@[simp]
theorem rEquiv_apply_symm (x : ↥(Set.range infiniteNatSetToReal)) : rEquiv (rEquiv.symm x) = x :=
  rEquiv.right_inv x

end Theory

namespace Test

open HolarchicSetLike.Defs
open HolarchicNatSet.Defs

-- Analyze the base-2 Liouville constant



end Test

end HolarchicNatSet
