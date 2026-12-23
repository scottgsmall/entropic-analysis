/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.AtomicEntropy

/-!
# The plateau dichotomy: what a strategic measure can and cannot see

This file answers the question "can a strategic choice of measure get around
Lebesgue point-blindness?" with a precise, Lean-verified dichotomy.

## The corrected distinction theorem

Under Lebesgue measure the primeReveal extropy is `⊤` at every stage for every
`x` with nonempty spectrum (`extropy_primeReveal_eq_top`) — a constant,
uninformative signal.  Under an all-positive PMF the extropy is finite
(`extropy_ne_top_of_positive_pmf`, `AtomicEntropy.lean`).  But *what
distinguishes finite from infinite spectra* is not boundedness — it is
**plateau**:

* **Finite spectrum ⟹ the primeReveal filtration plateaus in finite time**
  (`primeReveal_plateau_of_finite_spectrum`): once the prefix covers the whole
  (finite) spectrum, the observable stops changing.
* **Infinite spectrum ⟹ the filtration never plateaus**
  (`primeReveal_strictly_grows_of_infinite_spectrum`): for every stage `N`
  some later stage reveals a strictly larger smooth part at `x` itself.

Together (`primeReveal_plateau_iff_finite_spectrum`): for `x ≤ 1`,
**the filtration plateaus in finite time iff the spectrum is finite.**

## Honest refutation of the earlier conjecture

Our earlier conjecture ("finite spectrum ⟹ extropy plateaus, infinite spectrum
⟹ unbounded extropy growth") is **refuted** by `extropy_bounded_of_positive_pmf`:
under *any* all-positive PMF the extropy at `x` is bounded by the finite value
`log((p x)⁻¹)` at *every* stage of *every* filtration (the fiber always contains
`x` itself).  Unbounded extropy growth is impossible; the correct signal is
plateau vs. non-plateau, not bounded vs. unbounded.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace PlateauDichotomy

open Set MeasureTheory ENNReal
open Entropy.Defs
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-! ## 1. `primePrefix` basics -/

/-- The rank of `p` in `P`: the number of elements of `P` strictly below `p`. -/
private noncomputable def rankIn (P : Set ℕ) (p : ℕ) : ℕ := ({x ∈ P | x < p} : Set ℕ).ncard

lemma primePrefix_eq_rankIn (P : Set ℕ) (N : ℕ) : primePrefix P N = {p ∈ P | rankIn P p < N} := by
  rfl

lemma primePrefix_subset (P : Set ℕ) (N : ℕ) : primePrefix P N ⊆ P := by
  intro p hp
  exact hp.1

lemma primePrefix_mono' {P : Set ℕ} {k n : ℕ} (hkn : k ≤ n) : primePrefix P k ⊆ primePrefix P n := by
  intro p hp
  rw [primePrefix_eq_rankIn] at hp ⊢
  simp only [mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, lt_of_lt_of_le hp.2 hkn⟩

/-- Rank is strictly monotone along `P`. -/
lemma rankIn_strictMono {P : Set ℕ} {p q : ℕ} (hp : p ∈ P) (_hq : q ∈ P) (hpq : p < q) :
    rankIn P p < rankIn P q := by
  simp only [rankIn]
  have hsub : {x ∈ P | x < p} ⊆ {x ∈ P | x < q} := by
    intro x hx
    exact ⟨hx.1, lt_trans hx.2 hpq⟩
  have hmem : p ∈ {x ∈ P | x < q} := ⟨hp, hpq⟩
  have hnot : p ∉ {x ∈ P | x < p} := by simp
  have hfin : ({x ∈ P | x < q} : Set ℕ).Finite :=
    (Set.finite_Iio q).subset (by intro x hx; exact hx.2)
  have hss : {x ∈ P | x < p} ⊂ {x ∈ P | x < q} := by
    refine ⟨hsub, fun h => hnot (h hmem)⟩
  exact Set.ncard_lt_ncard hss hfin

/-- `primePrefix P N` is always finite (at most `N` elements, by rank injectivity). -/
lemma primePrefix_finite (P : Set ℕ) (N : ℕ) : (primePrefix P N).Finite := by
  classical
  have hr_inj : Set.InjOn (rankIn P) (primePrefix P N) := by
    intro p hp q hq hpq
    rw [primePrefix_eq_rankIn] at hp hq
    simp only [mem_ofPred_eq] at hp hq
    by_contra! hne
    rcases lt_trichotomy p q with h | h | h
    · have hlt := rankIn_strictMono hp.1 hq.1 h
      omega
    · exact hne h
    · have hlt := rankIn_strictMono hq.1 hp.1 h
      omega
  let f : primePrefix P N → Fin N := fun ⟨p, hp⟩ => ⟨rankIn P p, by
    rw [primePrefix_eq_rankIn] at hp
    simp only [mem_ofPred_eq] at hp
    exact hp.2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply hr_inj a.2 b.2
    exact congrArg Fin.val h
  haveI : Finite (primePrefix P N) := Finite.of_injective f hf
  exact Set.toFinite _

/-- For finite `P`, the prefix exhausts `P` once `n ≥ |P|`. -/
lemma primePrefix_eq_self_of_finite {P : Set ℕ} (hP : P.Finite) {n : ℕ} (hn : P.ncard ≤ n) :
    primePrefix P n = P := by
  apply Set.Subset.antisymm (primePrefix_subset P n)
  intro p hp
  rw [primePrefix_eq_rankIn]
  simp only [mem_ofPred_eq]
  refine ⟨hp, ?_⟩
  have hsub : {x ∈ P | x < p} ⊆ P \ {p} := by
    intro x hx
    exact ⟨hx.1, by simp [ne_of_lt hx.2]⟩
  have hfin : (P \ {p}).Finite := hP.subset Set.sdiff_subset
  have hss : P \ {p} ⊂ P := by
    refine ⟨Set.sdiff_subset, fun h => ?_⟩
    have : p ∈ P \ {p} := h hp
    simp at this
  have hcard : (P \ {p}).ncard < P.ncard := Set.ncard_lt_ncard hss hP
  have hle : rankIn P p ≤ (P \ {p}).ncard := by
    simp only [rankIn]
    exact Set.ncard_le_ncard hsub hfin
  omega

/-! ## 2. The plateau dichotomy -/

/-- **Finite spectrum ⟹ the primeReveal filtration plateaus in finite time.**
Once the prefix covers the whole (finite) spectrum, the observable is constant. -/
lemma primeReveal_plateau_of_finite_spectrum {x : ℝ} (hfin : (primeSpectrumOfReal x).Finite) :
    ∃ N, ∀ n ≥ N, primeReveal x n = primeReveal x N := by
  refine ⟨(primeSpectrumOfReal x).ncard, fun n hn => ?_⟩
  unfold primeReveal
  rw [primePrefix_eq_self_of_finite hfin hn,
    primePrefix_eq_self_of_finite hfin (le_refl _)]

/-- Monotonicity of the revealed value at a point along the filtration. -/
lemma primeReveal_mono' {x y : ℝ} {k n : ℕ} (hkn : k ≤ n) :
    primeReveal x k y ⊆ primeReveal x n y := by
  induction n, hkn using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n hkn ih => exact Set.Subset.trans ih primeReveal_mono

/-- `0` is never in the nat set of `x ≤ 1` (the lazy residual at 0 is `x ≤ 1 = w 0`). -/
lemma zero_not_mem_natSetOfReal {x : ℝ} (hx1 : x ≤ 1) : 0 ∉ natSetOfReal x := by
  simp only [natSetOfReal, realToInfiniteNatSet, mem_ofPred_eq, lazyRes, w, pow_zero,
    gt_iff_lt, not_lt]
  exact hx1

/-- **Infinite spectrum ⟹ the filtration never plateaus** (at the reference point `x`).
For every stage `N` there is a later stage revealing a strictly larger smooth part
at `x` itself.  Requires `x ≤ 1` so that every spectrum witness is positive. -/
lemma primeReveal_strictly_grows_of_infinite_spectrum {x : ℝ} (hx1 : x ≤ 1)
    (hinf : (primeSpectrumOfReal x).Infinite) :
    ∀ N, ∃ n > N, primeReveal x N x ⊂ primeReveal x n x := by
  intro N
  have hpref_fin : (primePrefix (primeSpectrumOfReal x) N).Finite := primePrefix_finite _ _
  -- pick a prime in the spectrum but not yet in the prefix
  obtain ⟨p, hp_spec, hp_pref⟩ : ∃ p, p ∈ primeSpectrumOfReal x ∧ p ∉ primePrefix (primeSpectrumOfReal x) N := by
    by_contra! h
    apply hinf
    exact hpref_fin.subset h
  simp only [primeSpectrumOfReal] at hp_spec
  rw [mem_primeDivisors_iff] at hp_spec
  obtain ⟨hp_prime, m, hm_mem, hp_dvd⟩ := hp_spec
  have hm0 : m ≠ 0 := by
    intro hmz
    subst m
    exact zero_not_mem_natSetOfReal hx1 hm_mem
  -- all prime factors of `m` lie in the spectrum
  have hfac : ∀ q, Nat.Prime q → q ∣ m → q ∈ primeSpectrumOfReal x := by
    intro q hq_prime hq_dvd
    simp only [primeSpectrumOfReal]
    rw [mem_primeDivisors_iff]
    exact ⟨hq_prime, m, hm_mem, hq_dvd⟩
  -- the finite set of prime factors of `m`
  let D := (Nat.divisors m).filter Nat.Prime
  have hD {q : ℕ} (hq_prime : Nat.Prime q) (hq_dvd : q ∣ m) : q ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hq_dvd, hm0⟩, hq_prime⟩
  have hD_mem {q : ℕ} (hqD : q ∈ D) : Nat.Prime q ∧ q ∣ m := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors] at hqD
    exact ⟨hqD.2, hqD.1.1⟩
  -- choose a stage `n > N` whose prefix contains every prime factor of `m`
  set n := max (N + 1) (D.sup (fun q => rankIn (primeSpectrumOfReal x) q + 1)) with hn_def
  have hn_gt : N < n := by
    rw [hn_def]
    omega
  have hq_pref {q : ℕ} (hqD : q ∈ D) : q ∈ primePrefix (primeSpectrumOfReal x) n := by
    obtain ⟨hq_prime, hq_dvd⟩ := hD_mem hqD
    have hq_spec : q ∈ primeSpectrumOfReal x := hfac q hq_prime hq_dvd
    have hq_rank : q ∈ primePrefix (primeSpectrumOfReal x) (rankIn (primeSpectrumOfReal x) q + 1) := by
      rw [primePrefix_eq_rankIn]
      simp only [mem_ofPred_eq]
      exact ⟨hq_spec, by omega⟩
    have hle : rankIn (primeSpectrumOfReal x) q + 1 ≤ n := by
      rw [hn_def]
      have hsup : rankIn (primeSpectrumOfReal x) q + 1 ≤
          D.sup (fun q => rankIn (primeSpectrumOfReal x) q + 1) :=
        Finset.le_sup (f := fun q => rankIn (primeSpectrumOfReal x) q + 1) hqD
      omega
    exact primePrefix_mono' hle hq_rank
  have hm_revealed : m ∈ primeReveal x n x := by
    simp only [primeReveal, smoothPart, mem_ofPred_eq]
    refine ⟨hm_mem, fun q hq_prime hq_dvd => hq_pref (hD hq_prime hq_dvd)⟩
  have hm_not_revealed : m ∉ primeReveal x N x := by
    simp only [primeReveal, smoothPart, mem_ofPred_eq]
    intro h
    exact hp_pref (h.2 p hp_prime hp_dvd)
  refine ⟨n, hn_gt, ?_⟩
  have hmono : primeReveal x N x ⊆ primeReveal x n x := primeReveal_mono' (by omega)
  exact ⟨hmono, fun h => hm_not_revealed (h hm_revealed)⟩

/-- **Plateau dichotomy.** For `x ≤ 1`: the primeReveal filtration at `x` plateaus in
finite time **iff** the prime spectrum of `x` is finite. -/
theorem primeReveal_plateau_iff_finite_spectrum {x : ℝ} (hx1 : x ≤ 1) :
    (∃ N, ∀ n ≥ N, primeReveal x n = primeReveal x N) ↔ (primeSpectrumOfReal x).Finite := by
  constructor
  · intro ⟨N, hN⟩
    by_contra! hinf
    obtain ⟨n, hn_gt, hss⟩ := primeReveal_strictly_grows_of_infinite_spectrum hx1 hinf N
    have heq := hN n (by omega)
    have hne' := hss.ne
    rw [heq] at hne'
    exact hne' rfl
  · intro hfin
    exact primeReveal_plateau_of_finite_spectrum hfin

/-! ## 3. Extropy consequences -/

/-- Under **any** finite measure, a plateau of the observable forces a plateau of
extropy: finite spectrum ⟹ the extropy sequence is eventually constant. -/
lemma extropy_plateau_of_finite_spectrum {x : ℝ} (hfin : (primeSpectrumOfReal x).Finite)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ N, ∀ n ≥ N, extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x n) μ =
      extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x N) μ := by
  obtain ⟨N, hN⟩ := primeReveal_plateau_of_finite_spectrum hfin
  refine ⟨N, fun n hn => ?_⟩
  rw [hN n hn]

/-- **Universal extropy bound.** The extropy at `x` never exceeds
`log(μ(univ) / μ({x}))`: the functional equivalence class always contains `x`
itself, so its measure is at least `μ({x})`. -/
lemma extropy_le_log_div_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (x : α) (f : α → β) :
    extropy (inferInstance : MeasurableSpace α) x f μ ≤
      ENNReal.log (μ Set.univ / μ {x}) := by
  unfold extropy
  apply ENNReal.log_monotone
  have hfiber : μ {x} ≤ μ (functionalEquivalenceClass x f) := by
    apply measure_mono
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    simp [functionalEquivalenceClass]
  -- μ univ / μ fiber ≤ μ univ / μ {x}  (antitone in the denominator)
  exact ENNReal.div_le_div_left hfiber (μ Set.univ)

/-- **Refutation of the "unbounded extropy growth" conjecture.** Under an all-positive
PMF, the extropy at `x` is bounded by the *finite* value `log((p x)⁻¹)` at every stage
of every filtration — so extropy growth can never certify infinitude.  The correct
signal is plateau vs. non-plateau (`primeReveal_plateau_iff_finite_spectrum`). -/
lemma extropy_bounded_of_positive_pmf {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hpos : ∀ a, p a ≠ 0) (x : α) (f : α → β) :
    extropy (inferInstance : MeasurableSpace α) x f p.toMeasure ≤ ENNReal.log ((p x)⁻¹) ∧
      ENNReal.log ((p x)⁻¹) ≠ ⊤ := by
  have hbound := extropy_le_log_div_singleton p.toMeasure x f
  rw [AtomicEntropy.toMeasure_univ p, AtomicEntropy.toMeasure_singleton p x, one_div] at hbound
  refine ⟨hbound, AtomicEntropy.log_ne_top ?_ ?_⟩
  · -- (p x)⁻¹ ≠ 0  ↔  p x ≠ ⊤
    rw [ENNReal.inv_ne_zero]
    exact PMF.apply_ne_top p x
  · -- (p x)⁻¹ ≠ ⊤  ↔  p x ≠ 0
    rw [ENNReal.inv_ne_top]
    exact hpos x

end PlateauDichotomy
