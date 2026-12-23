/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.RealEntropy

/-!
# Spectrum reduction: finite spectrum bounds the reciprocal sum of nat-set elements

**Theorem (reduction).** If `primeSpectrumOfReal x` is finite, say `= Q`, then every
element of `natSetOfReal x` is `Q`-smooth (all prime divisors in `Q`), so for every `X`:

  Σ_{m ∈ natSet, m ≤ X} 1/m  ≤  Σ_{m Q-smooth, m ≤ X} 1/m  ≤  ∏_{p ∈ Q} (1 − 1/p)⁻¹  <  ∞

The second inequality is a finite Euler-product bound, proved by induction on `Q`
peeling off one prime `p` at a time via the `padicValNat` decomposition
`m = p^(padicValNat p m) · (m / p^(padicValNat p m))`.

**Contrapositive (the useful direction).** If the partial reciprocal sums of the
nat-set elements are unbounded, the prime spectrum is infinite.  For irrational
`x ∈ [0,1)` the nat-set is exactly the set of 1-bit positions (bridge lemma
`mem_realToInfiniteNatSet_iff_bitR_of_irrational`), so this converts "infinitely
many primes in the spectrum of `e−2`" into an analytic question about its binary
digits: prove `Σ_{m : bitR m (e−2) = 1} 1/m = ∞`.

Quantitatively, Mertens' theorem gives `∏_{p ≤ P} (1−1/p)⁻¹ ~ e^γ ln P`, so a lower
bound `S(X)` on the partial reciprocal sum certifies `max spectrum ≥ exp(S(X)/e^γ)`.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace SpectrumReduction

open Finset
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-! ### 1. Set-theoretic core: nat-set elements are smooth over the spectrum -/

/-- `m` is `Q`-smooth: every prime divisor of `m` lies in `Q`. -/
def Smooth (Q : Set ℕ) (m : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ m → p ∈ Q

/-- Membership in the prime spectrum, unpacked from the definitions. -/
lemma mem_primeSpectrumOfReal_iff {x : ℝ} {p : ℕ} :
    p ∈ primeSpectrumOfReal x ↔ Nat.Prime p ∧ ∃ m ∈ natSetOfReal x, p ∣ m := by
  simp [primeSpectrumOfReal, primeDivisors]

/-- Every element of the nat-set is smooth over the prime spectrum. -/
lemma smooth_of_mem_natSet {x : ℝ} {m : ℕ} (hm : m ∈ natSetOfReal x) :
    Smooth (primeSpectrumOfReal x) m := by
  intro p hp hpd
  exact mem_primeSpectrumOfReal_iff.mpr ⟨hp, m, hm, hpd⟩

/-- If the spectrum is contained in `Q`, every nat-set element is `Q`-smooth. -/
lemma smooth_of_spectrum_subset {x : ℝ} {Q : Set ℕ} (hQ : primeSpectrumOfReal x ⊆ Q)
    {m : ℕ} (hm : m ∈ natSetOfReal x) : Smooth Q m :=
  fun p hp hpd => hQ (smooth_of_mem_natSet hm p hp hpd)

/-! ### 2. Geometric series bound -/

/-- Partial geometric sums are bounded by `(1 − r)⁻¹` for `0 ≤ r < 1`. -/
lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ range K, r ^ k ≤ (1 - r)⁻¹ := by
  have hr1' : r ≠ 1 := by linarith
  rw [geom_sum_eq hr1' K]
  have hpos : 0 < 1 - r := by linarith
  have hEq : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    rw [show r ^ K - 1 = -(1 - r ^ K) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
  rw [hEq, inv_eq_one_div]
  apply (div_le_div_iff_of_pos_right hpos).mpr
  have hrKnonneg : 0 ≤ r ^ K := pow_nonneg hr0 K
  linarith

/-- `j ≤ 2^j` for all `j` (elementary induction). -/
lemma le_two_pow_self (j : ℕ) : j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ j := by positivity
      omega

/-! ### 3. The finite Euler-product bound (the analytic heart) -/

/-- **Finite Euler-product bound.** For a finset `Q` of primes, the reciprocal sum of
`Q`-smooth numbers up to `X` is at most `∏_{p ∈ Q} (1 − 1/p)⁻¹`, for every `X`.
Proof by induction on `Q`, peeling off one prime `p` via the `padicValNat`
decomposition `m = p^k · m'` with `k = padicValNat p m`, `m' = m / p^k` (so `p ∤ m'`
and `m'` is smooth over `Q \ {p}`). -/
lemma sum_reciprocal_smooth_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (X : ℕ) :
    ∑ m ∈ (Icc 1 X).filter (fun m => ∀ p, Nat.Prime p → p ∣ m → p ∈ (Q : Set ℕ)),
      (1 / m : ℝ)
    ≤ ∏ p ∈ Q, ((1 - 1 / (p : ℝ))⁻¹) := by
  revert hQ X
  induction Q using Finset.induction with
  | empty =>
      intro _hQ X
      -- only `m = 1` is `∅`-smooth among `m ≥ 1` (every `m ≥ 2` has a prime divisor)
      have hsub : (Icc 1 X).filter (fun m => ∀ p, Nat.Prime p → p ∣ m → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm with ⟨⟨h1, _hX⟩, hs⟩
        have hm1 : m = 1 := by
          by_contra! hmne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hmne
          have hmem : p ∈ (∅ : Finset ℕ) := hs p hp hpd
          simp at hmem
        simp [hm1]
      calc
        ∑ m ∈ (Icc 1 X).filter (fun m => ∀ p, Nat.Prime p → p ∣ m → p ∈ (∅ : Finset ℕ)),
            (1 / m : ℝ) ≤ ∑ m ∈ ({1} : Finset ℕ), (1 / m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ = 1 := by norm_num
        _ = ∏ p ∈ (∅ : Finset ℕ), ((1 - 1 / (p : ℝ))⁻¹) := by simp
  | @insert p Q hpQ ih =>
      intro hQ X
      have hp_prime : Nat.Prime p := hQ p (mem_insert_self p Q)
      have hQ' : ∀ q ∈ Q, Nat.Prime q := fun q hq => hQ q (mem_insert_of_mem hq)
      letI : Fact p.Prime := ⟨hp_prime⟩
      have hp2 : 2 ≤ p := hp_prime.two_le
      set S := (Icc 1 X).filter (fun m => ∀ q, Nat.Prime q → q ∣ m → q ∈ (insert p Q : Finset ℕ)) with hS
      set T := (Icc 1 X).filter (fun m => ∀ q, Nat.Prime q → q ∣ m → q ∈ (Q : Set ℕ)) with hT
      set k := fun m : ℕ => padicValNat p m with hk
      set m' := fun m : ℕ => m / p ^ padicValNat p m with hm'
      have hmem_S {m : ℕ} (hm : m ∈ S) : 1 ≤ m ∧ m ≤ X ∧ ∀ q, Nat.Prime q → q ∣ m → q ∈ (insert p Q : Finset ℕ) := by
        simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨hm.1.1, hm.1.2, hm.2⟩
      have hpos_of_mem_S {m : ℕ} (hm : m ∈ S) : 0 < m := by
        have := (hmem_S hm).1
        omega
      -- reconstruction: `m = p^k · m'` for `m ≠ 0` (in ℕ and in ℝ)
      have hrecon (m : ℕ) (hm : m ≠ 0) : p ^ k m * m' m = m := by
        dsimp [k, m']
        exact Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := m))
      have hreconR (m : ℕ) (hm : m ≠ 0) : (p : ℝ) ^ k m * (m' m : ℝ) = (m : ℝ) := by
        exact_mod_cast hrecon m hm
      -- the map `m ↦ (k m, m' m)` is injective on `S` (reconstruction)
      have hinj : Set.InjOn (fun m : ℕ => (k m, m' m)) (S : Set ℕ) := by
        intro a ha b hb heq
        rcases Prod.mk.inj heq with ⟨hkeq, hm'eq⟩
        calc
          a = p ^ k a * m' a := (hrecon a (Nat.ne_of_gt (hpos_of_mem_S ha))).symm
          _ = p ^ k b * m' b := by rw [hkeq, hm'eq]
          _ = b := hrecon b (Nat.ne_of_gt (hpos_of_mem_S hb))
      -- the image lands in `range (X+1) ×ˢ T`
      have himage : Finset.image (fun m : ℕ => (k m, m' m)) S ⊆ (range (X + 1)) ×ˢ T := by
        intro t ht
        rw [Finset.mem_image] at ht
        rcases ht with ⟨m, hm, rfl⟩
        rw [Finset.mem_product]
        have hSm := hmem_S hm
        have hmX : m ≤ X := hSm.2.1
        have hposm : 0 < m := by omega
        have hkm : p ^ k m ∣ m := by
          dsimp [k]
          exact pow_padicValNat_dvd (p := p) (n := m)
        have hk_mem : k m ∈ range (X + 1) := by
          rw [Finset.mem_range]
          have hple : p ^ k m ≤ m := Nat.le_of_dvd hposm hkm
          have h2le : 2 ^ k m ≤ p ^ k m := Nat.pow_le_pow_left hp2 (k m)
          have hkle : k m ≤ 2 ^ k m := le_two_pow_self (k m)
          omega
        have hm'_mem : m' m ∈ T := by
          rw [hT, Finset.mem_filter, Finset.mem_Icc]
          have hm'pos : 0 < m' m := by
            dsimp [m']
            exact Nat.div_pos (Nat.le_of_dvd hposm hkm) (by positivity)
          have hm'le : m' m ≤ X := le_trans (Nat.div_le_self m _) hmX
          refine ⟨⟨hm'pos, hm'le⟩, ?_⟩
          intro q hq_prime hqdvd
          have hdiv : m' m ∣ m := by
            refine ⟨p ^ k m, ?_⟩
            rw [mul_comm]
            exact (hrecon m (Nat.ne_of_gt hposm)).symm
          have hqdvd_m : q ∣ m := dvd_trans hqdvd hdiv
          have hqmem : q ∈ (insert p Q : Finset ℕ) := hSm.2.2 q hq_prime hqdvd_m
          have hp_not : ¬ p ∣ m' m := by
            intro hpdvd
            have hfac : p ^ (padicValNat p m + 1) ∣ p ^ padicValNat p m * m' m := by
              rw [pow_succ]
              exact mul_dvd_mul_left (p ^ padicValNat p m) hpdvd
            have hpow : p ^ (padicValNat p m + 1) ∣ m := by
              rwa [hrecon m (Nat.ne_of_gt hposm)] at hfac
            exact (pow_succ_padicValNat_not_dvd (p := p) (Nat.ne_of_gt hposm)) hpow
          rw [Finset.mem_insert] at hqmem
          rcases hqmem with (hqp | hqQ)
          · exfalso; exact hp_not (hqp ▸ hqdvd)
          · exact hqQ
        exact ⟨hk_mem, hm'_mem⟩
      calc
        ∑ m ∈ S, (1 / m : ℝ) = ∑ m ∈ S, (1 : ℝ) / ((p : ℝ) ^ k m * (m' m : ℝ)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [hreconR m (Nat.ne_of_gt (hpos_of_mem_S hm))]
        _ = ∑ t ∈ Finset.image (fun m : ℕ => (k m, m' m)) S,
            (1 : ℝ) / ((p : ℝ) ^ t.1 * (t.2 : ℝ)) := by
          rw [Finset.sum_image hinj]
        _ ≤ ∑ t ∈ (range (X + 1)) ×ˢ T, (1 : ℝ) / ((p : ℝ) ^ t.1 * (t.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himage (fun i _ _ => by positivity)
        _ = (∑ kk ∈ range (X + 1), ((p : ℝ)⁻¹) ^ kk) * (∑ m ∈ T, (1 / m : ℝ)) := by
          rw [Finset.sum_product]
          have hterm (kk m : ℕ) : (1 : ℝ) / ((p : ℝ) ^ kk * (m : ℝ)) =
              ((p : ℝ)⁻¹) ^ kk * (1 / (m : ℝ)) := by
            rw [div_eq_mul_inv, mul_inv, ← inv_pow]
            ring
          simp_rw [hterm]
          rw [← Finset.sum_mul_sum]
        _ ≤ (1 - 1 / (p : ℝ))⁻¹ * (∏ q ∈ Q, ((1 - 1 / (q : ℝ))⁻¹)) := by
          apply mul_le_mul
          · have hr0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
            have hr1 : (p : ℝ)⁻¹ < 1 := by
              rw [inv_lt_one₀ (by positivity : 0 < (p : ℝ))]
              exact_mod_cast hp_prime.one_lt
            simpa [one_div] using geom_sum_le_inv_one_sub hr0 hr1 (X + 1)
          · exact ih hQ' X
          · exact Finset.sum_nonneg (fun i _ => by positivity)
          · have hp1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
              have hp' : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
              have hdiv : (1 : ℝ) / p < 1 := (div_lt_one (by positivity : 0 < (p : ℝ))).mpr hp'
              linarith
            exact (inv_pos.mpr hp1).le
        _ = ∏ q ∈ insert p Q, ((1 - 1 / (q : ℝ))⁻¹) := by rw [Finset.prod_insert hpQ]

/-! ### 4. The reduction theorem -/

/-- **Reduction theorem, quantitative form.** If the prime spectrum of `x` is finite,
every partial reciprocal sum of nat-set elements is bounded by the Euler product over
the spectrum. -/
theorem partial_reciprocal_sum_le_of_finite_spectrum {x : ℝ}
    (hfin : (primeSpectrumOfReal x).Finite) (X : ℕ) :
    ∑ m ∈ (Icc 1 X).filter (fun m => m ∈ natSetOfReal x), (1 / m : ℝ)
    ≤ ∏ p ∈ hfin.toFinset, ((1 - 1 / (p : ℝ))⁻¹) := by
  have hQ : ∀ p ∈ hfin.toFinset, Nat.Prime p := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact (mem_primeSpectrumOfReal_iff.mp hp).1
  have hsub : (Icc 1 X).filter (fun m => m ∈ natSetOfReal x) ⊆
      (Icc 1 X).filter (fun m => ∀ p, Nat.Prime p → p ∣ m → p ∈ (hfin.toFinset : Set ℕ)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmX⟩, hmN⟩
    refine ⟨⟨hm1, hmX⟩, fun p hp hpd => ?_⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact mem_primeSpectrumOfReal_iff.mpr ⟨hp, m, hmN, hpd⟩
  calc
    ∑ m ∈ (Icc 1 X).filter (fun m => m ∈ natSetOfReal x), (1 / m : ℝ)
        ≤ ∑ m ∈ (Icc 1 X).filter (fun m => ∀ p, Nat.Prime p → p ∣ m → p ∈ (hfin.toFinset : Set ℕ)),
            (1 / m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ ∏ p ∈ hfin.toFinset, ((1 - 1 / (p : ℝ))⁻¹) := sum_reciprocal_smooth_le _ hQ X

/-- **Reduction theorem (contrapositive form).** If the partial reciprocal sums of the
nat-set elements are unbounded, the prime spectrum is infinite. -/
theorem infinite_spectrum_of_unbounded_reciprocal_sums {x : ℝ}
    (hub : ∀ C : ℝ, ∃ X : ℕ,
      C < ∑ m ∈ (Icc 1 X).filter (fun m => m ∈ natSetOfReal x), (1 / m : ℝ)) :
    (primeSpectrumOfReal x).Infinite := by
  by_contra! h
  obtain ⟨X, hX⟩ := hub (∏ p ∈ h.toFinset, ((1 - 1 / (p : ℝ))⁻¹))
  have hle := partial_reciprocal_sum_le_of_finite_spectrum h X
  linarith

/-- **Bit-level form.** For irrational `x ∈ [0,1)`, the nat-set is exactly the set of
1-bit positions, so unbounded reciprocal sums of 1-bit positions force an infinite
prime spectrum.  This is the form to attack for `x = e − 2` and `x = π − 3`. -/
theorem infinite_spectrum_of_unbounded_bit_reciprocal_sums {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hirr : Irrational x)
    (hub : ∀ C : ℝ, ∃ X : ℕ,
      C < ∑ m ∈ (Icc 1 X).filter (fun m => bitR m x = 1), (1 / m : ℝ)) :
    (primeSpectrumOfReal x).Infinite := by
  apply infinite_spectrum_of_unbounded_reciprocal_sums
  intro C
  obtain ⟨X, hX⟩ := hub C
  refine ⟨X, ?_⟩
  have heq : (Icc 1 X).filter (fun m => m ∈ natSetOfReal x) =
      (Icc 1 X).filter (fun m => bitR m x = 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, hX'⟩, hm⟩
      refine ⟨⟨h1, hX'⟩, ?_⟩
      exact (mem_realToInfiniteNatSet_iff_bitR_of_irrational hx0 hx1 hirr (by omega : 0 < m)).mp hm
    · rintro ⟨⟨h1, hX'⟩, hb⟩
      refine ⟨⟨h1, hX'⟩, ?_⟩
      exact (mem_realToInfiniteNatSet_iff_bitR_of_irrational hx0 hx1 hirr (by omega : 0 < m)).mpr hb
  rw [heq]
  exact hX

/-- **Restatement.** The spectrum is infinite iff prime divisors of nat-set elements
are unbounded (equivalently: largest prime factors of 1-bit positions are unbounded). -/
theorem infinite_spectrum_iff_unbounded_prime_divisors {x : ℝ} :
    (primeSpectrumOfReal x).Infinite ↔
    ∀ P : ℕ, ∃ m ∈ natSetOfReal x, ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ P < p := by
  constructor
  · intro hinf P
    have hnot : ¬ primeSpectrumOfReal x ⊆ Set.Icc 0 P := by
      intro hsub
      apply hinf
      exact (Set.finite_Icc 0 P).subset hsub
    rw [Set.subset_def] at hnot
    simp only [not_forall] at hnot
    obtain ⟨p, hp, hpnot⟩ := hnot
    rw [Set.mem_Icc] at hpnot
    have hPp : P < p := by omega
    rcases mem_primeSpectrumOfReal_iff.mp hp with ⟨hp_prime, m, hm, hpd⟩
    exact ⟨m, hm, p, hp_prime, hpd, hPp⟩
  · intro h
    by_contra! hfin
    obtain ⟨P, hP⟩ := hfin.bddAbove
    obtain ⟨m, hm, p, hp_prime, hpd, hPp⟩ := h P
    have hp_mem : p ∈ primeSpectrumOfReal x :=
      mem_primeSpectrumOfReal_iff.mpr ⟨hp_prime, m, hm, hpd⟩
    have hle : p ≤ P := hP hp_mem
    omega

end SpectrumReduction
