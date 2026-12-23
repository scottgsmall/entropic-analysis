/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.EntropyTheory

/-!
# Entropy of Real Numbers

We quantify the **intropy**, **extropy**, and **total entropy** of a real number
`x` using the established definitions of `EntropyDefs.lean` (unchanged):

* `extropy m x f μ = log (μ univ / μ (f ⁻¹' {f x}))`
* `intropy m x f μ = log (μ (f ⁻¹' {f x}) / μ (equivalenceClass (sigmaAlgebraOf m) x))`
* `entropy m x μ  = log (μ univ / μ (equivalenceClass (sigmaAlgebraOf m) x))`

with conservation `intropy + extropy = entropy` (`EntropyTheory`).

**Choice of space, σ-algebra, measure.**  The space is `ℝ` with the Borel
σ-algebra; the measure is normalized Lebesgue measure on `[0,1]`,
`realMeasure = volume.restrict (Icc 0 1)`, a probability measure.  The nat set
representation of `HolarchicNatSetTheory` enters through the observables: the
binary Cauchy series `rS(S) = Σ_{k∈S} 2⁻ᵏ` converging to `x` is revealed by
its partial sums, i.e. by the first `n` bits of `S(x) = realToInfiniteNatSet x`.

**Sequence-independence.**  Total entropy `entropy m x μ` depends only on the
point `x` (and `m`, `μ`) — never on a choice of converging sequence.  Each real
has many Cauchy sequences at different rates, but the extropy below is anchored
to the *canonical* binary nat-set series, so no arbitrary choice enters.

**Two filtrations reveal information about `x`:**
1. *Bit prefix* `bitPrefix n` (first `n` terms of the binary Cauchy series):
   `extropy = n·log 2`, strictly increasing in `n`.
2. *Prime-spectrum prefix* `primeReveal x n`: the part of the nat set `S(x)`
   consisting of integers built only from the first `n` primes of the prime
   spectrum `primeDivisors S(x)`.  Increasing `n` reveals more of `S(x)`
   (`primeReveal_mono`, `primeReveal_eventually`), and extropy along this
   filtration is nondecreasing (`extropy_primeReveal_mono`).

Because the Borel σ-algebra separates points and `realMeasure` is non-atomic,
the σ-algebra equivalence class of `x` is the singleton `{x}` of measure `0`,
so the **total entropy of every real is `⊤`** (`entropy_eq_top`) — conserved,
i.e. independent of the observable — while the finite-stage extropies grow
without bound as the sequence converges to `x`. -/

set_option linter.style.longLine false

namespace RealEntropy

open MeasureTheory
open ENNReal
open Set
open HolarchicMeasureTheory.Defs
open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open Entropy.Defs

/-! ### The probability measure and σ-algebra -/

/-- Normalized Lebesgue measure on `[0,1]`: the probability measure under which
the nat-set coding `rS` is the canonical binary expansion. -/
noncomputable def realMeasure : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance : IsProbabilityMeasure realMeasure := by
  refine ⟨?_⟩
  change volume.restrict (Set.Icc (0:ℝ) 1) univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma realMeasure_univ : realMeasure (univ : Set ℝ) = 1 := by
  change volume.restrict (Set.Icc (0:ℝ) 1) univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma realMeasure_singleton (x : ℝ) : realMeasure ({x} : Set ℝ) = 0 := by
  change volume.restrict (Set.Icc (0:ℝ) 1) {x} = 0
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

/-! ### Total entropy: conserved, and equal to `⊤` -/

private lemma sigmaClass_eq_singleton (x : ℝ) :
    equivalenceClass (sigmaAlgebraOf (inferInstance : MeasurableSpace ℝ)) x = {x} := by
  ext y
  constructor
  · intro h
    have hm : ({x} : Set ℝ) ∈ sigmaAlgebraOf (inferInstance : MeasurableSpace ℝ) := by
      unfold sigmaAlgebraOf; exact measurableSet_singleton x
    have hmem := h {x} hm
    have hx : x ∈ ({x} : Set ℝ) := by simp
    rw [Set.mem_singleton_iff]
    exact hmem.mp hx
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    intro s _
    simp

/-- Total entropy of a real number.  It depends only on the point `x`, the
σ-algebra, and the measure — never on any Cauchy sequence converging to `x`. -/
lemma entropy_eq_top (x : ℝ) :
    entropy (inferInstance : MeasurableSpace ℝ) x realMeasure = ⊤ := by
  unfold entropy
  rw [sigmaClass_eq_singleton, realMeasure_singleton, realMeasure_univ]
  rw [ENNReal.div_zero one_ne_zero, log_top]

/-! ### Refinement monotonicity of extropy -/

/-- If `f` refines `g` (i.e. `g = h ∘ f`), the functional class of `f` is
smaller, so its extropy is larger: revealing more information increases extropy. -/
lemma extropy_le_of_refines {α β γ : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (g : α → γ) (h : ∃ h : β → γ, g = h ∘ f) (μ : Measure α) [IsFiniteMeasure μ] :
    extropy m x g μ ≤ extropy m x f μ := by
  obtain ⟨h, hh⟩ := h
  rw [hh]
  unfold extropy
  apply ENNReal.log_le_log
  have hsub : f ⁻¹' {f x} ⊆ (h ∘ f) ⁻¹' {h (f x)} := by
    intro y hy
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply] at hy ⊢
    rw [hy]
  exact ENNReal.div_le_div_left (measure_mono hsub) (μ univ)

/-! ### Filtration 1: bit prefix (first `n` terms of the binary Cauchy series) -/

/-- The observable revealing the first `n` bits of the nat set representation:
`bitPrefix n x = ⌊2ⁿ x⌋₊` is the integer formed by the first `n` binary digits,
which determines the `n`-th partial sum of the Cauchy series `Σ_{k∈S(x)} 2⁻ᵏ`. -/
noncomputable def bitPrefix (n : ℕ) : ℝ → ℕ := fun x => ⌊(2:ℝ)^n * x⌋₊

private lemma two_pow_pos (n : ℕ) : (0:ℝ) < (2:ℝ)^n := by positivity

lemma realMeasure_funcClass_bitPrefix {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    realMeasure (functionalEquivalenceClass x (bitPrefix n)) = ((1:ℝ≥0∞)/2)^n := by
  have h2n : (0:ℝ) < (2:ℝ)^n := two_pow_pos n
  have hxpos : (0:ℝ) ≤ (2:ℝ)^n * x := by positivity
  have hkf := (Nat.floor_eq_iff hxpos).mp rfl
  have hk_lt : (⌊(2:ℝ)^n * x⌋₊ : ℝ) < (2:ℝ)^n := by
    have h : (2:ℝ)^n * x < (2:ℝ)^n := by
      simpa using mul_lt_mul_of_pos_left hx1 h2n
    nlinarith
  have hk_succ_le : (⌊(2:ℝ)^n * x⌋₊ : ℝ) + 1 ≤ (2:ℝ)^n := by
    have hkn : ⌊(2:ℝ)^n * x⌋₊ < 2 ^ n := by exact_mod_cast hk_lt
    exact_mod_cast Nat.succ_le_of_lt hkn
  have hclass : functionalEquivalenceClass x (bitPrefix n) ∩ Set.Icc (0:ℝ) 1 =
      Set.Ico ((⌊(2:ℝ)^n * x⌋₊ : ℝ) / (2:ℝ)^n) (((⌊(2:ℝ)^n * x⌋₊ : ℝ)+1) / (2:ℝ)^n) := by
    ext y
    simp only [functionalEquivalenceClass, mem_preimage, mem_singleton_iff, mem_inter_iff,
      mem_Icc, mem_Ico, bitPrefix]
    constructor
    · rintro ⟨hfloor, ⟨hy0, hy1⟩⟩
      have hfy := (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (2:ℝ)^n * y)).mp hfloor
      rw [div_le_iff₀ h2n, lt_div_iff₀ h2n]
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ h2n] at h1
      rw [lt_div_iff₀ h2n] at h2
      have hy0 : (0:ℝ) ≤ y := by nlinarith
      have hy1 : y < 1 :=
        lt_of_mul_lt_mul_right (by nlinarith : y * (2:ℝ)^n < 1 * (2:ℝ)^n) h2n.le
      refine ⟨?_, hy0, hy1.le⟩
      apply (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (2:ℝ)^n * y)).mpr
      constructor <;> nlinarith
  have hmeas : MeasurableSet (functionalEquivalenceClass x (bitPrefix n)) := by
    by_cases hk0 : ⌊(2:ℝ)^n * x⌋₊ = 0
    · have h_eq : functionalEquivalenceClass x (bitPrefix n) = Set.Iio ((1:ℝ) / (2:ℝ)^n) := by
        ext y
        simp only [functionalEquivalenceClass, mem_preimage, mem_singleton_iff, mem_Iio, bitPrefix,
          hk0, Nat.floor_eq_zero]
        constructor
        · intro h; rw [lt_div_iff₀ h2n]; nlinarith
        · intro h; rw [lt_div_iff₀ h2n] at h; nlinarith
      rw [h_eq]
      exact measurableSet_Iio
    · have h_eq : functionalEquivalenceClass x (bitPrefix n) =
          Set.Ico ((⌊(2:ℝ)^n * x⌋₊ : ℝ) / (2:ℝ)^n) (((⌊(2:ℝ)^n * x⌋₊ : ℝ)+1) / (2:ℝ)^n) := by
        ext y
        simp only [functionalEquivalenceClass, mem_preimage, mem_singleton_iff, mem_Ico, bitPrefix]
        constructor
        · intro h
          have hy : (1:ℝ) ≤ (2:ℝ)^n * y := by
            by_contra hc
            have h0 : ⌊(2:ℝ)^n * y⌋₊ = 0 := by rw [Nat.floor_eq_zero]; nlinarith
            rw [h0] at h; exact hk0 h.symm
          have hfy := (Nat.floor_eq_iff (by linarith : (0:ℝ) ≤ (2:ℝ)^n * y)).mp h
          rw [div_le_iff₀ h2n, lt_div_iff₀ h2n]
          constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          rw [div_le_iff₀ h2n] at h1
          rw [lt_div_iff₀ h2n] at h2
          have hpos : (0:ℝ) ≤ (2:ℝ)^n * y := by nlinarith
          apply (Nat.floor_eq_iff hpos).mpr
          constructor <;> nlinarith
      rw [h_eq]
      exact measurableSet_Ico
  change volume.restrict (Set.Icc (0:ℝ) 1) (functionalEquivalenceClass x (bitPrefix n)) = _
  rw [Measure.restrict_apply hmeas, hclass, Real.volume_Ico, ← sub_div, add_sub_cancel_left]
  have hr : (1:ℝ) / (2:ℝ)^n = (2:ℝ)⁻¹ ^ n := by
    rw [one_div]; exact (inv_pow 2 n).symm
  have he : ((1:ℝ≥0∞)/2)^n = (2:ℝ≥0∞)⁻¹ ^ n := by
    rw [ENNReal.div_eq_inv_mul, mul_one]
  rw [hr, he, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)]
  simp

/-- Extropy revealed by the first `n` digits of the nat-set representation is
exactly `n·log 2`. -/
lemma extropy_bitPrefix_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure
      = (n : EReal) * ENNReal.log 2 := by
  unfold extropy
  rw [realMeasure_univ, realMeasure_funcClass_bitPrefix hx0 hx1 n]
  have h1 : (1:ℝ≥0∞) / ((1:ℝ≥0∞)/2)^n = (2:ℝ≥0∞)^n := by
    have h2 : ((1:ℝ≥0∞)/2)^n = ((2:ℝ≥0∞)^n)⁻¹ := by
      have h : ((1:ℝ≥0∞)/2) = (2:ℝ≥0∞)⁻¹ := by rw [ENNReal.div_eq_inv_mul, mul_one]
      rw [h, ← ENNReal.inv_pow]
    rw [h2]; simp
  rw [h1, ENNReal.log_pow]

private lemma bitPrefix_refines (n : ℕ) :
    ∃ h : ℕ → ℕ, bitPrefix n = h ∘ bitPrefix (n+1) := by
  refine ⟨fun k => k / 2, ?_⟩
  ext y
  change ⌊(2:ℝ)^n * y⌋₊ = ⌊(2:ℝ)^(n+1) * y⌋₊ / 2
  by_cases hy : (0:ℝ) ≤ (2:ℝ)^n * y
  · have hy' : (0:ℝ) ≤ y := by nlinarith [two_pow_pos n, hy]
    set k := ⌊(2:ℝ)^(n+1) * y⌋₊ with hkdef
    have hkf : (k : ℝ) ≤ (2:ℝ)^(n+1) * y ∧ (2:ℝ)^(n+1) * y < (k : ℝ) + 1 :=
      (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (2:ℝ)^(n+1) * y)).mp hkdef.symm
    have hpow : (2:ℝ)^(n+1) * y = 2 * ((2:ℝ)^n * y) := by rw [pow_succ]; ring
    have hcast_hi : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
    have hmod := Nat.div_add_mod k 2
    have hmodle : k % 2 ≤ 1 := by omega
    have hmodle' : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmodle
    have hcast_lo : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    apply (Nat.floor_eq_iff hy).mpr
    constructor <;> nlinarith
  · have h0 : ⌊(2:ℝ)^n * y⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by nlinarith [two_pow_pos n, hy] : (2:ℝ)^n * y < 1)
    have hk0 : ⌊(2:ℝ)^(n+1) * y⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by rw [pow_succ]; nlinarith [two_pow_pos n, hy])
    rw [h0, hk0]

/-- Extropy increases as more digits of the nat-set representation are revealed. -/
lemma extropy_bitPrefix_mono {x : ℝ} (n : ℕ) :
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure ≤
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix (n+1)) realMeasure :=
  extropy_le_of_refines _ x (bitPrefix (n+1)) (bitPrefix n) (bitPrefix_refines n) realMeasure

/-- Conservation along the bit filtration: `intropy + extropy = total entropy`. -/
lemma intropy_add_extropy_bitPrefix {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    intropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure +
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure =
    entropy (inferInstance : MeasurableSpace ℝ) x realMeasure := by
  apply Entropy.Theory.intropy_plus_extropy_equals_entropy
  change realMeasure (functionalEquivalenceClass x (bitPrefix n)) ≠ 0
  rw [realMeasure_funcClass_bitPrefix hx0 hx1 n]
  simp

/-- Intropy at every finite bit stage is `⊤`: the functional class has positive
measure `(1/2)^n` while the σ-algebra equivalence class is the null singleton
`{x}`, so the intropy ratio is `⊤`.  Conservation `intropy + extropy = ⊤`
(`intropy_add_extropy_bitPrefix`, `entropy_eq_top`) then holds with finite extropy
`n·log 2` absorbed into `⊤`. -/
private lemma intropy_bitPrefix_eq_top {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    intropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure = ⊤ := by
  unfold intropy
  rw [realMeasure_funcClass_bitPrefix hx0 hx1 n, sigmaClass_eq_singleton,
    realMeasure_singleton]
  rw [ENNReal.div_zero (pow_ne_zero n (by norm_num : (1:ℝ≥0∞)/2 ≠ 0)), log_top]

/-- Extropy strictly increases along the bit filtration — the quantitative form of
`extropy_bitPrefix_mono`: the revealed measure shrinks from `(1/2)^n` to
`(1/2)^(n+1)`, so extropy grows from `n·log 2` to `(n+1)·log 2`. -/
private lemma extropy_bitPrefix_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure <
    extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix (n+1)) realMeasure := by
  unfold extropy
  rw [realMeasure_univ, realMeasure_funcClass_bitPrefix hx0 hx1 n,
    realMeasure_funcClass_bitPrefix hx0 hx1 (n+1)]
  have h1 : ∀ m : ℕ, (1:ℝ≥0∞) / ((1:ℝ≥0∞)/2)^m = (2:ℝ≥0∞)^m := by
    intro m
    have h2 : ((1:ℝ≥0∞)/2)^m = ((2:ℝ≥0∞)^m)⁻¹ := by
      have h : ((1:ℝ≥0∞)/2) = (2:ℝ≥0∞)⁻¹ := by rw [ENNReal.div_eq_inv_mul, mul_one]
      rw [h, ← ENNReal.inv_pow]
    rw [h2]; simp
  rw [h1 n, h1 (n+1)]
  have hp : (2:ℝ≥0∞)^n < (2:ℝ≥0∞)^(n+1) := by
    have h : ((2:ℕ)^n : ℝ≥0∞) < ((2:ℕ)^(n+1) : ℝ≥0∞) := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self n)
    simpa using h
  have hlt : ENNReal.log ((2:ℝ≥0∞)^n) < ENNReal.log ((2:ℝ≥0∞)^(n+1)) :=
    ENNReal.log_strictMono hp
  exact_mod_cast hlt

/-- **Unbounded extropy:** along the bit filtration the extropy `n·log 2` eventually
exceeds every real bound — the finite-stage extropies grow without bound as the
binary series converges to `x`, while total entropy stays `⊤`. -/
private lemma extropy_bitPrefix_eventually_gt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (C : ℝ) :
    ∀ᶠ n in Filter.atTop,
      (C : EReal) < extropy (inferInstance : MeasurableSpace ℝ) x (bitPrefix n) realMeasure := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (ENNReal.log 2 : EReal) = (Real.log 2 : ℝ) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num)]
  obtain ⟨N, hN⟩ := exists_nat_gt (C / Real.log 2)
  have hN' : C < (N:ℝ) * Real.log 2 := by
    rw [← div_mul_cancel₀ C hc.ne']
    exact mul_lt_mul_of_pos_right hN hc
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [extropy_bitPrefix_eq hx0 hx1 n, hlog]
  exact_mod_cast lt_of_lt_of_le hN' (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc.le)

/-! ### Bridge: the bit-prefix filtration determines the nat-set bits -/

/-- **Bridge lemma:** the bit-prefix observable determines the first `n` bits:
if `⌊2ⁿ x⌋₊ = ⌊2ⁿ y⌋₊` then `bitR k x = bitR k y` for all `1 ≤ k ≤ n`.
(At level `j ≤ n` the floor `⌊2ʲ z⌋` is the nat-division `m / 2^(n-j)`, where
`m = ⌊2ⁿ z⌋₊`, so the bits depend only on `bitPrefix n`.) -/
private lemma bitPrefix_eq_imp_bitR_eq {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) {n : ℕ}
    (h : bitPrefix n x = bitPrefix n y) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    bitR k x = bitR k y := by
  have h2n : (0:ℝ) < (2:ℝ)^n := two_pow_pos n
  have hxnn : (0:ℝ) ≤ (2:ℝ)^n * x := by positivity
  have hyn : (0:ℝ) ≤ (2:ℝ)^n * y := by positivity
  simp only [bitPrefix] at h
  set m := ⌊(2:ℝ)^n * x⌋₊ with hm
  have hmY : ⌊(2:ℝ)^n * y⌋₊ = m := h.symm.trans hm
  have hxb := (Nat.floor_eq_iff hxnn).mp hm.symm
  have hyb := (Nat.floor_eq_iff hyn).mp hmY
  -- floor at level j ≤ n is the nat-division m / 2^(n-j)
  have hfloor : ∀ z : ℝ, ∀ j : ℕ, j ≤ n → (0 ≤ z) →
      (m ≤ (2:ℝ)^n * z → (2:ℝ)^n * z < (m:ℝ) + 1 →
      ⌊(2:ℝ)^j * z⌋ = ((m / 2^(n-j) : ℕ) : ℤ)) := by
    intro z j hj hz hzl hzr
    have hd : (0:ℝ) < (2:ℝ)^(n-j) := two_pow_pos (n-j)
    have hpow : (2:ℝ)^(n-j) * (2:ℝ)^j = (2:ℝ)^n := by
      rw [← pow_add]; congr; omega
    have hmod : 2^(n-j) * (m / 2^(n-j)) + m % 2^(n-j) = m := Nat.div_add_mod m (2^(n-j))
    have hlt : m % 2^(n-j) < 2^(n-j) := Nat.mod_lt _ (by positivity : 0 < 2^(n-j))
    have hcast2 : ((2^(n-j) : ℕ) : ℝ) = (2:ℝ)^(n-j) := by push_cast; rfl
    have hmod' : ((2^(n-j) : ℕ) : ℝ) * ((m / 2^(n-j) : ℕ) : ℝ) + ((m % 2^(n-j) : ℕ) : ℝ) = (m:ℝ) := by
      exact_mod_cast hmod
    have hlt' : ((m % 2^(n-j) : ℕ) : ℝ) + 1 ≤ ((2^(n-j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hcast : ((m / 2^(n-j) : ℕ) : ℝ) ≤ (m:ℝ) / (2:ℝ)^(n-j) := by
      rw [← hcast2]; exact Nat.cast_div_le
    have hcastz : (((m / 2^(n-j) : ℕ) : ℤ) : ℝ) = ((m / 2^(n-j) : ℕ) : ℝ) := by push_cast; rfl
    rw [Int.floor_eq_iff, hcastz]
    constructor
    · have h2 : (m:ℝ) ≤ (2:ℝ)^(n-j) * ((2:ℝ)^j * z) := by
        rw [← mul_assoc, hpow]; exact hzl
      have h2' : (m:ℝ) / (2:ℝ)^(n-j) ≤ (2:ℝ)^j * z :=
        (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact h2)
      linarith
    · have h1 : (2:ℝ)^j * z * (2:ℝ)^(n-j) < (m:ℝ) + 1 := by nlinarith [hpow, hzr]
      have h2 : ((m:ℝ) + 1) / (2:ℝ)^(n-j) ≤ ((m / 2^(n-j) : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd, ← hcast2]
        nlinarith [hmod', hlt']
      have h3 : (2:ℝ)^j * z < ((m:ℝ) + 1) / (2:ℝ)^(n-j) := (lt_div_iff₀ hd).mpr h1
      linarith
  have hxk := hfloor x k hk2 hx0 hxb.1 hxb.2
  have hxk1 := hfloor x (k-1) (by omega) hx0 hxb.1 hxb.2
  have hyk := hfloor y k hk2 hy0 hyb.1 hyb.2
  have hyk1 := hfloor y (k-1) (by omega) hy0 hyb.1 hyb.2
  have hsub : n - (k-1) = n - k + 1 := by omega
  rw [bitR, bitR, hxk, hxk1, hyk, hyk1, hsub]

/-- **Bridge to the nat sets of the two constants:** if the first `n` bits of
`e−2` and `π−3` agree, then `eNatSet` and `piNatSet` agree on `[1, n]`. -/
private lemma bitPrefix_eq_imp_natSet_agree {n : ℕ}
    (h : bitPrefix n (Real.exp 1 - 2) = bitPrefix n (Real.pi - 3)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) : (k ∈ eNatSet ↔ k ∈ piNatSet) := by
  have hx0 : 0 ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have hy0 : 0 ≤ Real.pi - 3 := by linarith [three_lt_pi]
  have hbit := bitPrefix_eq_imp_bitR_eq hx0 hy0 h hk1 hk2
  constructor
  · intro hk
    rw [mem_piNatSet_iff (by omega)]
    have hke : k ∈ eNatSet := hk
    simp only [eNatSet, Set.mem_ofPred_eq] at hke
    rw [← hbit]; exact hke.2
  · intro hk
    rw [mem_piNatSet_iff (by omega)] at hk
    simp only [eNatSet, Set.mem_ofPred_eq]
    exact ⟨by omega, by rw [hbit]; exact hk⟩

/-! ### Filtration 2: prime-spectrum prefix

Limiting the nat set of `x` to those integers that can be made from the first
`n` primes of the prime spectrum of `x` reveals more of `S(x)` as `n` grows. -/

/-- The nat set representation of a real number. -/
noncomputable def natSetOfReal (x : ℝ) : Set ℕ := realToInfiniteNatSet x

/-- The prime spectrum of a real number. -/
noncomputable def primeSpectrumOfReal (x : ℝ) : Set ℕ := primeDivisors (natSetOfReal x)

/-- The recursive prime spectrum of a real number: primes appearing anywhere in
the full recursive factorization (exponents included) of some 1-bit position
of `x`.  It contains the conventional prime spectrum. -/
noncomputable def recursivePrimeSpectrumOfReal (x : ℝ) : Set ℕ :=
  recursivePrimeDivisors (natSetOfReal x)

theorem primeSpectrumOfReal_subset_recursivePrimeSpectrumOfReal (x : ℝ) :
    primeSpectrumOfReal x ⊆ recursivePrimeSpectrumOfReal x :=
  primeDivisors_subset_recursivePrimeDivisors _

/-! ### Bridge: lazy nat set = standard 1-bit positions for `e−2` and `π−3`

`eMinusTwo` / `piMinusThree` are *defined* as `infiniteNatSetToReal` of their
standard bitR-1-bit sets (`eNatSet` / `piNatSet`), so `rInv_r` identifies the
lazy nat set `realToInfiniteNatSet` with the standard 1-bit positions.  This
connects the bitR-based PMH witness certificates (`PrimeMultiplesCommon`) to
`primeSpectrumOfReal` — the spectrum as defined through the lazy encoding used
throughout this file.  (For general non-dyadic `x` the same identification
holds; the dyadic case is exactly where lazy and standard expansions differ.) -/

/-- The lazy nat set of `e−2` equals its standard 1-bit position set `eNatSet`. -/
theorem natSetOfReal_eMinusTwo : natSetOfReal (Real.exp 1 - 2) = eNatSet := by
  rw [natSetOfReal, ← eMinusTwo_eq_e_minus_two]
  exact rInv_r ⟨eNatSet, eNatSet_infinite⟩

/-- Membership in the lazy nat set of `e−2` is exactly a standard 1-bit at a
positive position. -/
theorem mem_natSetOfReal_eMinusTwo_iff {m : ℕ} :
    m ∈ natSetOfReal (Real.exp 1 - 2) ↔ 0 < m ∧ bitR m (Real.exp 1 - 2) = 1 := by
  rw [natSetOfReal_eMinusTwo]
  simp only [eNatSet, Set.mem_ofPred_eq]

/-- The lazy nat set of `π−3` equals its standard 1-bit position set `piNatSet`. -/
theorem natSetOfReal_piMinusThree : natSetOfReal (Real.pi - 3) = piNatSet := by
  rw [natSetOfReal, ← piMinusThree_eq_pi_minus_three]
  exact rInv_r ⟨piNatSet, piNatSet_infinite⟩

/-- Membership in the lazy nat set of `π−3` is exactly a standard 1-bit at a
positive position. -/
theorem mem_natSetOfReal_piMinusThree_iff {m : ℕ} (hm : 0 < m) :
    m ∈ natSetOfReal (Real.pi - 3) ↔ bitR m (Real.pi - 3) = 1 := by
  rw [natSetOfReal_piMinusThree, mem_piNatSet_iff hm]

/-- The lazy-encoding prime spectrum of `e−2` equals the bitR-based spectrum
`eNatSetPrimeDivisors` — so PMH certificates apply to `primeSpectrumOfReal`. -/
theorem primeSpectrumOfReal_eMinusTwo_eq :
    primeSpectrumOfReal (Real.exp 1 - 2) = eNatSetPrimeDivisors := by
  rw [primeSpectrumOfReal, natSetOfReal_eMinusTwo, eNatSetPrimeDivisors]

/-- The lazy-encoding prime spectrum of `π−3` equals the bitR-based spectrum
`piNatSetPrimeDivisors`. -/
theorem primeSpectrumOfReal_piMinusThree_eq :
    primeSpectrumOfReal (Real.pi - 3) = piNatSetPrimeDivisors := by
  rw [primeSpectrumOfReal, natSetOfReal_piMinusThree, piNatSetPrimeDivisors]

open Classical in
/-- The first `n` primes of a prime set `P`, in increasing order (by rank). -/
def primePrefix (P : Set ℕ) (n : ℕ) : Set ℕ :=
  {p ∈ P | ({q ∈ P | q < p} : Set ℕ).ncard < n}

private lemma primePrefix_mono {P : Set ℕ} {n : ℕ} : primePrefix P n ⊆ primePrefix P (n+1) := by
  intro p hp
  simp only [primePrefix, mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, by omega⟩

/-- The part of `S` consisting of integers all of whose prime factors lie in `Q`
("`Q`-smooth part of `S`"). -/
def smoothPart (Q : Set ℕ) (S : Set ℕ) : Set ℕ :=
  {m ∈ S | ∀ p, Nat.Prime p → p ∣ m → p ∈ Q}

private lemma smoothPart_mono_left {Q Q' S : Set ℕ} (h : Q ⊆ Q') : smoothPart Q S ⊆ smoothPart Q' S := by
  intro m hm
  simp only [smoothPart, mem_ofPred_eq] at hm ⊢
  exact ⟨hm.1, fun p hp hpd => h (hm.2 p hp hpd)⟩

/-- The prime-prefix observable: at stage `n`, reveal the part of the nat set of
`y` smooth over the first `n` primes of the prime spectrum of the reference
real `x`.  At `y = x` this is the revealed sub-nat-set of `x`. -/
noncomputable def primeReveal (x : ℝ) (n : ℕ) : ℝ → Set ℕ :=
  fun y => smoothPart (primePrefix (primeSpectrumOfReal x) n) (natSetOfReal y)

/-- Increasing the prime-spectrum prefix reveals a larger sub-nat-set. -/
lemma primeReveal_mono {x y : ℝ} {n : ℕ} :
    primeReveal x n y ⊆ primeReveal x (n+1) y :=
  smoothPart_mono_left (primePrefix_mono (P := primeSpectrumOfReal x))

private lemma primeReveal_refines (x : ℝ) (n : ℕ) :
    ∃ h : Set ℕ → Set ℕ, primeReveal x n = h ∘ primeReveal x (n+1) := by
  refine ⟨fun A =>
    {m ∈ A | ∀ p, Nat.Prime p → p ∣ m → p ∈ primePrefix (primeSpectrumOfReal x) n}, ?_⟩
  ext y m
  simp only [primeReveal, Function.comp_apply, smoothPart, natSetOfReal, realToInfiniteNatSet,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hmS, hQ⟩
    exact ⟨⟨hmS, fun p hp hpd => primePrefix_mono (hQ p hp hpd)⟩, hQ⟩
  · rintro ⟨⟨hmS, hQ'⟩, hQ⟩
    exact ⟨hmS, hQ⟩

/-- Extropy increases as the finite prime-spectrum prefix lengthens. -/
lemma extropy_primeReveal_mono (x : ℝ) (n : ℕ) :
    extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x n) realMeasure ≤
    extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x (n+1)) realMeasure :=
  extropy_le_of_refines _ x (primeReveal x (n+1)) (primeReveal x n) (primeReveal_refines x n)
    realMeasure

/-- Exhaustion: every nonzero element of the nat set of `x` is built from finitely
many primes of the spectrum, hence is revealed at some finite prefix length. -/
lemma primeReveal_eventually (x : ℝ) {m : ℕ} (hm : m ∈ natSetOfReal x) (hm0 : m ≠ 0) :
    ∃ n, m ∈ primeReveal x n x := by
  classical
  have hPmem : ∀ p, Nat.Prime p → p ∣ m → p ∈ primeSpectrumOfReal x := by
    intro p hp hpd
    exact ⟨hp, m, hm, hpd⟩
  set D := (Nat.divisors m).filter Nat.Prime with hD
  have hDfin : ∀ p, Nat.Prime p → p ∣ m → p ∈ D := by
    intro p hp hpd
    simp only [hD, Finset.mem_filter]
    exact ⟨by simp [Nat.mem_divisors, hpd, hm0], hp⟩
  refine ⟨D.sup (fun p => ({q ∈ primeSpectrumOfReal x | q < p} : Set ℕ).ncard) + 1, ?_⟩
  simp only [primeReveal, smoothPart, primePrefix, mem_ofPred_eq]
  refine ⟨hm, ?_⟩
  intro p hp hpd
  refine ⟨hPmem p hp hpd, ?_⟩
  have hpD : p ∈ D := hDfin p hp hpd
  have hle : ({q ∈ primeSpectrumOfReal x | q < p} : Set ℕ).ncard ≤
      D.sup (fun p => ({q ∈ primeSpectrumOfReal x | q < p} : Set ℕ).ncard) :=
    Finset.le_sup (f := fun p => ({q ∈ primeSpectrumOfReal x | q < p} : Set ℕ).ncard) hpD
  omega

/-! ### Arithmetic classes: eventual periodicity (the rationality signature)

A real `x` is rational iff its binary expansion is eventually periodic, i.e.
iff `natSetOfReal x` is eventually periodic.  In entropy terms this is the
statement that the tail of the nat set carries no new information: membership
of `n` in the tail is determined by the finite window `{N, …, N+T-1}`. -/

/-- `S ⊆ ℕ` is eventually periodic with period `T`: membership is eventually
periodic with period `T`. -/
def EventuallyPeriodic (S : Set ℕ) (T : ℕ) : Prop :=
  0 < T ∧ ∃ N : ℕ, ∀ n ≥ N, (n ∈ S ↔ n + T ∈ S)

/-- In the tail, membership along an arithmetic progression with difference `T`
is constant. -/
lemma eventuallyPeriodic_progression {S : Set ℕ} {T N : ℕ} (_hT : 0 < T)
    (hper : ∀ n ≥ N, (n ∈ S ↔ n + T ∈ S)) (m q : ℕ) (_hm : m < T) :
    (N + m + q * T ∈ S) ↔ (N + m ∈ S) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show N + m + (q + 1) * T = (N + m + q * T) + T by ring]
    exact (hper (N + m + q * T) (by omega)).symm.trans ih

/-- Finite description: for `n ≥ N`, membership of `n` in `S` is determined by the
residue `N + (n - N) % T`, which lies in the finite window `[N, N + T)`. -/
theorem eventuallyPeriodic_mem_iff {S : Set ℕ} {T N : ℕ} (hT : 0 < T)
    (hper : ∀ n ≥ N, (n ∈ S ↔ n + T ∈ S)) {n : ℕ} (hn : N ≤ n) :
    n ∈ S ↔ (N + (n - N) % T) ∈ S := by
  have hmd : n - N = (n - N) % T + ((n - N) / T) * T := by
    rw [mul_comm]; exact (Nat.mod_add_div (n - N) T).symm
  have h : n = N + (n - N) % T + ((n - N) / T) * T := by
    have h1 : n = N + (n - N) := by omega
    conv_lhs => rw [h1, hmd]
    ring
  conv_lhs => rw [h]
  exact eventuallyPeriodic_progression hT hper _ _ (Nat.mod_lt _ hT)

/-- If `S` is eventually periodic with period `T` and infinite, then every prime
not dividing `T` lies in the prime spectrum (Chinese remainder theorem: the
arithmetic progression `n₀ + kT` hits a multiple of `p`). -/
theorem prime_mem_primeDivisors_of_eventuallyPeriodic {S : Set ℕ} {T : ℕ}
    (hS : EventuallyPeriodic S T) {p : ℕ} (hp : Nat.Prime p) (hpT : ¬ p ∣ T)
    (hSinf : S.Infinite) : p ∈ primeDivisors S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hT, N, hper⟩ := hS
  obtain ⟨n₀, hn₀S, hn₀N⟩ : ∃ n₀, n₀ ∈ S ∧ N ≤ n₀ := by
    by_contra hc
    push Not at hc
    exact hSinf (Set.Finite.subset (Set.finite_lt_nat N) fun n hn => hc n hn)
  have hstep : ∀ k : ℕ, n₀ + k * T ∈ S := by
    intro k
    induction k with
    | zero => simpa using hn₀S
    | succ k ih =>
      have hN : N ≤ n₀ + k * T := by omega
      rw [show n₀ + (k + 1) * T = (n₀ + k * T) + T by ring]
      exact (hper _ hN).mp ih
  have hcop : Nat.Coprime T p := (hp.coprime_iff_not_dvd.mpr hpT).symm
  set u : (ZMod p)ˣ := ZMod.unitOfCoprime T hcop with hudef
  have hu : (u : ZMod p) = (T : ZMod p) := ZMod.coe_unitOfCoprime T hcop
  set k : ZMod p := (-(n₀ : ZMod p)) * (u⁻¹ : (ZMod p)ˣ) with hkdef
  have hk : k * (T : ZMod p) = -(n₀ : ZMod p) := by
    rw [hkdef, ← hu, mul_assoc, Units.inv_mul, mul_one]
  have : NeZero p := ⟨hp.pos.ne'⟩
  set k' := k.val with hk'def
  have hk'cast : (k' : ZMod p) = k := by
    rw [hk'def, ZMod.natCast_zmod_val]
  have hzero : ((n₀ + k' * T : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hk'cast, hk]
    simp
  have hdvd : p ∣ n₀ + k' * T := (ZMod.natCast_eq_zero_iff _ p).mp hzero
  exact ⟨hp, n₀ + k' * T, hstep k', hdvd⟩

/-- Corollary: an eventually periodic infinite nat set has a cofinite prime
spectrum — it contains every prime not dividing the period. -/
theorem primeDivisors_cofinite_of_eventuallyPeriodic {S : Set ℕ} {T : ℕ}
    (hS : EventuallyPeriodic S T) (hSinf : S.Infinite) :
    ∀ p, Nat.Prime p → ¬ p ∣ T → p ∈ primeDivisors S :=
  fun _p hp hpT => prime_mem_primeDivisors_of_eventuallyPeriodic hS hp hpT hSinf

/-! ### Concrete instance: the Liouville constant has infinite prime spectrum -/

theorem primeSpectrumOfReal_liouville_infinite :
    (primeSpectrumOfReal (rS baseTwoLiouvilleConstantNatSet)).Infinite := by
  unfold primeSpectrumOfReal natSetOfReal
  have h_inv := rInv_r ⟨baseTwoLiouvilleConstantNatSet, by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    refine ⟨Nat.factorial (n+1), ⟨n+1, rfl⟩, ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.self_le_factorial (n+1))⟩
  have h_eq : rS baseTwoLiouvilleConstantNatSet =
      infiniteNatSetToReal ⟨baseTwoLiouvilleConstantNatSet, by
        refine Set.infinite_of_forall_exists_gt fun n => ?_
        refine ⟨Nat.factorial (n+1), ⟨n+1, rfl⟩, ?_⟩
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.self_le_factorial (n+1))⟩ := rfl
  rw [h_eq, h_inv]
  exact baseTwoLiouvilleConstantNatSetPrimeDivisorsInfinite

end RealEntropy
