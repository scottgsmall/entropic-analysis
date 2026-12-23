/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.EntropyDefs


/-! Measure-theoretic Analysis of Entropy -/

set_option linter.style.emptyLine false


namespace Entropy

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs
open Set
open ENNReal


namespace Theory

open Defs

lemma extropy_nonneg {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) : 0 ≤ extropy m x f μ := by
  unfold extropy
  have h1 : 0 < μ univ := μ.measure_univ_pos.2 hμ
  have h2 : μ (f ⁻¹' {f x}) ≤ μ univ := measure_mono (subset_univ _)
  have h4 : (1 : ℝ≥0∞) ≤ μ univ / μ (f ⁻¹' {f x}) := by
    by_cases h3 : μ (f ⁻¹' {f x}) = 0
    · rw [h3, ENNReal.div_zero h1.ne']
      exact le_top
    · have hf0 : μ (f ⁻¹' {f x}) ≠ 0 := h3
      have hfT : μ (f ⁻¹' {f x}) ≠ ∞ :=
        (h2.trans_lt (measure_lt_top μ univ)).ne
      rw [div_eq_mul_inv]
      calc (1 : ℝ≥0∞)
          = μ (f ⁻¹' {f x}) * (μ (f ⁻¹' {f x}))⁻¹ := (ENNReal.mul_inv_cancel hf0 hfT).symm
        _ ≤ μ univ * (μ (f ⁻¹' {f x}))⁻¹ := mul_le_mul_left h2 _
  rw [← log_one]
  exact log_le_log_iff.2 h4

lemma intropy_nonneg {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ]
    (hf : (1 : ℝ≥0∞) ≤ μ (f ⁻¹' {f x}) / μ (equivalenceClass (sigmaAlgebraOf m) x)) :
    0 ≤ intropy m x f μ := by
  unfold intropy
  rw [← log_one]
  exact log_le_log hf

private lemma intropy_ratio_cancel {a b c : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) :
    (a / c) * (b / a) = b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm, mul_assoc,
    ← mul_assoc a⁻¹ a c⁻¹, mul_comm a⁻¹ a, ENNReal.mul_inv_cancel ha ha', one_mul]

lemma intropy_plus_extropy_equals_entropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] (hf : μ (f ⁻¹' {f x}) ≠ 0) :
    intropy m x f μ + extropy m x f μ = entropy m x μ := by
  have h2 : μ (f ⁻¹' {f x}) ≤ μ univ := measure_mono (subset_univ _)
  have hT : μ (f ⁻¹' {f x}) ≠ ∞ :=
    (h2.trans_lt (measure_lt_top μ univ)).ne
  have hr : μ (functionalEquivalenceClass x f) / μ (equivalenceClass (sigmaAlgebraOf m) x)
        * (μ univ / μ (functionalEquivalenceClass x f))
      = μ univ / μ (equivalenceClass (sigmaAlgebraOf m) x) :=
    intropy_ratio_cancel hf hT
  unfold intropy extropy entropy
  rw [← ENNReal.log_mul_add, hr]


end Theory


namespace Test

open Defs
open Theory

namespace MinimalMinkowskiSpacetimeExample

/-!
## Example: Entropy, Intropy, and Extropy in Minkowski Spacetime

We model a minimal 1+1 dimensional Minkowski spacetime as a finite set of
4 events. Each event is labeled by a `Fin 4` index, and we define a
"time slice" observable that partitions the events into two time slices
(t=0: events {0, 1}, t=1: events {2, 3}).

- **Universe** `α := Fin 4` (four spacetime events)
- **Measurable space**: discrete σ-algebra (all subsets measurable),
  representing full observability of all events
- **Measure** `μ`: counting measure (each event equally weighted)
- **Observable** `f`: time projection (`timeSlice`), grouping events by time coordinate

For a reference event `x = 0` (at time t=0, spatial position 0):
- The σ-algebra equivalence class is the singleton `{0}`
  (discrete σ-algebra distinguishes all events)
- The functional equivalence class is `{0, 1}` (all events at time t=0)

This gives:
- **Extropy** = log(μ(univ) / μ(f⁻¹({f x}))) = log(4/2) = log 2
  (entropy associated with what the observable *cannot* distinguish — the two events at t=0)
- **Intropy** = log(μ(f⁻¹({f x})) / μ(equivalence class)) = log(2/1) = log 2
  (entropy associated with what the observable *can* distinguish within the equivalence class)
- **Total entropy** = log(μ(univ) / μ(equivalence class)) = log(4/1) = log 4

Conservation: intropy + extropy = log 2 + log 2 = log 4 = entropy ✓
-/

/-- Time slice observable: events 0,1 are at t=0; events 2,3 are at t=1. -/
private def timeSlice : Fin 4 → Fin 2 := fun x => if x.val < 2 then 0 else 1

/-- Reference event: (t=0, x=0) in 1+1D Minkowski spacetime. -/
private def event : Fin 4 := 0

/-- Counting measure on the 4-event spacetime. -/
noncomputable def spacetimeMeasure : Measure (Fin 4) := Measure.count

noncomputable instance : IsFiniteMeasure spacetimeMeasure := by
  unfold spacetimeMeasure; infer_instance

/-- In the discrete σ-algebra on Fin 4, every set is measurable. -/
private lemma measurableSet_all (s : Set (Fin 4)) :
    MeasurableSet[(inferInstance : MeasurableSpace (Fin 4))] s :=
  MeasurableSet.of_discrete (s := s)

/-- Preimage of {timeSlice event} under timeSlice is {0, 1}. -/
private lemma preimage_eq : timeSlice ⁻¹' {timeSlice event} = {(0 : Fin 4), 1} := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, Fin.isValue, mem_insert_iff, timeSlice, event]
  fin_cases y <;> decide

/-- The functional equivalence class of event 0 under timeSlice is {0, 1}. -/
private lemma functionalClass_eq : functionalEquivalenceClass event timeSlice =
    {(0 : Fin 4), 1} := by
  unfold functionalEquivalenceClass
  exact preimage_eq

/-- The σ-algebra equivalence class of event 0 in the discrete σ-algebra is {0}. -/
private lemma sigmaClass_eq :
    equivalenceClass (sigmaAlgebraOf (inferInstance : MeasurableSpace (Fin 4))) event
      = {event} := by
  ext y
  constructor
  · intro h
    have h_singleton : ({event} : Set (Fin 4)) ∈
        sigmaAlgebraOf (inferInstance : MeasurableSpace (Fin 4)) := by
      unfold sigmaAlgebraOf
      exact measurableSet_all _
    have hmem := h {event} h_singleton
    have hy : y ∈ ({event} : Set (Fin 4)) := hmem.mp (by simp [event])
    simp only [mem_singleton_iff] at hy
    subst hy
    simp
  · intro h
    have hy' : y = event := by
      simpa using h
    subst hy'
    intro s _
    simp

/-- Measure of the universe: 4 events. -/
private lemma mu_univ : spacetimeMeasure Set.univ = (4 : ℝ≥0∞) := by
  unfold spacetimeMeasure
  rw [Measure.count_apply (measurableSet_all Set.univ)]
  simp

/-- Measure of a singleton: 1. -/
private lemma mu_singleton (a : Fin 4) : spacetimeMeasure ({a} : Set (Fin 4)) = (1 : ℝ≥0∞) := by
  unfold spacetimeMeasure
  rw [Measure.count_apply (measurableSet_all {a})]
  simp

/-- Measure of a two-element set: 2. -/
private lemma mu_pair (a b : Fin 4) (hne : a ≠ b) :
    spacetimeMeasure ({a, b} : Set (Fin 4)) = (2 : ℝ≥0∞) := by
  unfold spacetimeMeasure
  rw [Measure.count_apply (measurableSet_all {a, b})]
  have hfin : ({a, b} : Set (Fin 4)).Finite := by
    rw [Set.finite_insert]
    exact Set.finite_singleton _
  rw [hfin.encard_eq_coe_toFinset_card]
  simp [hne]

/-- Extropy: log(μ(univ) / μ(f⁻¹({f x}))) = log(4/2). -/
example : extropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice spacetimeMeasure =
    ENNReal.log ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) := by
  unfold extropy
  rw [functionalClass_eq, mu_pair 0 1 (by decide), mu_univ]

/-- Intropy: log(μ(f⁻¹({f x})) / μ(equivalence class)) = log(2/1). -/
example : intropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice spacetimeMeasure =
    ENNReal.log ((2 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold intropy
  rw [functionalClass_eq, sigmaClass_eq, mu_pair 0 1 (by decide), mu_singleton event]

/-- Total entropy: log(μ(univ) / μ(equivalence class)) = log(4/1). -/
example : entropy (inferInstance : MeasurableSpace (Fin 4)) event spacetimeMeasure =
    ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold entropy
  rw [sigmaClass_eq, mu_singleton event, mu_univ]

/-- Conservation of total entropy: intropy + extropy = entropy. -/
example : intropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice spacetimeMeasure +
    extropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice spacetimeMeasure =
    entropy (inferInstance : MeasurableSpace (Fin 4)) event spacetimeMeasure := by
  apply intropy_plus_extropy_equals_entropy
  rw [preimage_eq, mu_pair 0 1 (by decide)]
  simp

/-- Extropy is non-negative. -/
example : 0 ≤ extropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice
    spacetimeMeasure := by
  apply extropy_nonneg
  unfold spacetimeMeasure
  intro h
  have huniv : Measure.count (Set.univ : Set (Fin 4)) = (4 : ℝ≥0∞) := by
    rw [Measure.count_apply (measurableSet_all Set.univ)]
    simp
  rw [h] at huniv
  simp at huniv

/-- Intropy is non-negative (since μ(f⁻¹({f x})) / μ(equiv class) = 2/1 ≥ 1). -/
example : 0 ≤ intropy (inferInstance : MeasurableSpace (Fin 4)) event timeSlice
    spacetimeMeasure := by
  apply intropy_nonneg
  rw [preimage_eq, sigmaClass_eq, mu_pair 0 1 (by decide), mu_singleton event]
  norm_num


end MinimalMinkowskiSpacetimeExample


namespace ContinuousMinkowskiSpacetimeExample

/-!
## Continuous Minkowski Spacetime Example

We model 1+1D Minkowski spacetime as the continuous real line ℝ,
partitioned into 4 unit-length "event cells"
(Ico 0 1, Ico 1 2, Ico 2 3, Ico 3 4) via a generating set.

- **Universe** α := ℝ
- **σ-algebra** m: generated by the 4 intervals
  {Ico 0 1, Ico 1 2, Ico 2 3, Ico 3 4}
- **Measure** μ: pushforward of counting measure on Fin 4 via midpoints,
  giving each cell measure 1 (total mass 4)
- **Observable** f: time slice — f(t) = 0 if t ∈ Ico 0 2, else 1

For event x = 0.5 (in cell [0,1)):
- σ-algebra equivalence class = Ico 0 1 (μ = 1)
- functional equivalence class = Ico 0 2 (μ = 2)
- extropy = log(4/2), intropy = log(2/1), entropy = log(4/1)
- Conservation: log 2 + log 2 = log 4 ✓

### Connection to Special Relativity: Invariance of the Spacetime Interval

In special relativity, the spacetime interval Δs² = c²Δt² − Δx² is invariant
under Lorentz transformations: different inertial observers disagree on the
time and space separations Δt and Δx, but all agree on Δs².

The conservation law `intropy + extropy = entropy` is the information-theoretic
analogue of this invariance:

| Special Relativity          | Entropy theory                              |
|-----------------------------|---------------------------------------------|
| Spacetime interval Δs²      | Total entropy `entropy m x μ`               |
| Time separation Δt          | Intropy `intropy m x f μ`                   |
| Space separation Δx         | Extropy `extropy m x f μ`                   |
| Lorentz boost (change of frame) | Change of observable `f`                |
| Δs² invariant under boosts  | intropy + extropy = entropy, independent of `f` |

Just as a Lorentz boost mixes Δt and Δx but leaves Δs² unchanged, changing the
observable `f` redistributes entropy between intropy and extropy but leaves the
total `entropy m x μ` unchanged — because `entropy` depends only on the
σ-algebra `m` and the reference event `x`, not on the choice of `f`.

Below we demonstrate this with four different observables on the same spacetime
(same `m`, `x`, `μ`), corresponding to four different "inertial frames":

| Observable | Functional class    | μ   | Intropy       | Extropy       | Entropy |
|------------|---------------------|-----|---------------|---------------|---------|
| `f` (time) | Ico 0 2             | 2   | log(2/1)=log 2| log(4/2)=log 2| log 4   |
| `f_space`  | Ico 0 1 ∪ Ico 2 3   | 2   | log(2/1)=log 2| log(4/2)=log 2| log 4   |
| `f_cell`   | Ico 0 1             | 1   | log(1/1)=0    | log(4/1)=log 4| log 4   |
| `f_const`  | univ                | 4   | log(4/1)=log 4| log(4/4)=0    | log 4   |

In every frame, intropy + extropy = log 4 = entropy. ✓
-/

@[instance_reducible]
def m : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom {Set.Ico (0:ℝ) 1, Set.Ico 1 2, Set.Ico 2 3, Set.Ico 3 4}

def g : Fin 4 → ℝ := fun i => (i.val : ℝ) + 0.5

lemma g_measurable : @Measurable (Fin 4) ℝ _ m g := by
  intro s _hs
  exact MeasurableSet.of_discrete (s := g ⁻¹' s)

noncomputable def μ : @Measure ℝ m :=
  @Measure.map (Fin 4) ℝ _ m g Measure.count

noncomputable instance : IsFiniteMeasure μ := by
  unfold μ; infer_instance

lemma mu_univ : μ Set.univ = (4 : ℝ≥0∞) := by
  unfold μ
  have h := @Measure.map_apply (Fin 4) ℝ _ m Measure.count g g_measurable
            Set.univ MeasurableSet.univ
  rw [h, Set.preimage_univ, Measure.count_apply MeasurableSet.univ]
  have hfin : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  rw [hfin.encard_eq_coe_toFinset_card]
  norm_num

lemma measurable_Ico_01 : MeasurableSet[m] (Set.Ico (0:ℝ) 1) :=
  MeasurableSpace.measurableSet_generateFrom (by simp)

lemma measurable_Ico_12 : MeasurableSet[m] (Set.Ico 1 2) :=
  MeasurableSpace.measurableSet_generateFrom (by simp)

lemma measurable_Ico_02 : MeasurableSet[m] (Set.Ico (0:ℝ) 2) := by
  have h_eq : Set.Ico (0:ℝ) 2 = Set.Ico (0:ℝ) 1 ∪ Set.Ico 1 2 := by
    ext t; constructor
    · intro ht; rcases ht with ⟨ht1, ht2⟩
      by_cases h : t < 1
      · exact Or.inl ⟨ht1, h⟩
      · exact Or.inr ⟨by linarith, ht2⟩
    · intro ht; rcases ht with (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩)
      · exact ⟨ht1, by linarith⟩
      · exact ⟨by linarith, ht2⟩
  rw [h_eq]
  exact MeasurableSet.union measurable_Ico_01 measurable_Ico_12

lemma measurable_singleton_fin4 (a : Fin 4) : MeasurableSet ({(a)} : Set (Fin 4)) :=
  MeasurableSet.of_discrete (s := {a})

lemma measurable_pair_fin4 (a b : Fin 4) : MeasurableSet ({a, b} : Set (Fin 4)) :=
  MeasurableSet.of_discrete (s := {a, b})

lemma mu_Ico_01 : μ (Set.Ico (0:ℝ) 1) = (1 : ℝ≥0∞) := by
  unfold μ
  have h := @Measure.map_apply (Fin 4) ℝ _ m Measure.count g g_measurable (Set.Ico (0:ℝ) 1)
    measurable_Ico_01
  rw [h]
  have h_preimage : g ⁻¹' Set.Ico (0:ℝ) 1 = {(0 : Fin 4)} := by
    ext i; fin_cases i <;> simp [g] <;> norm_num
  rw [h_preimage, Measure.count_apply (measurable_singleton_fin4 0)]
  have hfin : ({(0 : Fin 4)} : Set (Fin 4)).Finite := Set.finite_singleton _
  rw [hfin.encard_eq_coe_toFinset_card]
  norm_num

lemma mu_Ico_02 : μ (Set.Ico (0:ℝ) 2) = (2 : ℝ≥0∞) := by
  unfold μ
  have h := @Measure.map_apply (Fin 4) ℝ _ m Measure.count g g_measurable (Set.Ico (0:ℝ) 2)
    measurable_Ico_02
  rw [h]
  have h_preimage : g ⁻¹' Set.Ico (0:ℝ) 2 = {(0 : Fin 4), 1} := by
    ext i; fin_cases i <;> simp [g] <;> norm_num
  rw [h_preimage, Measure.count_apply (measurable_pair_fin4 0 1)]
  have hfin : ({0, 1} : Set (Fin 4)).Finite := by
    rw [Set.finite_insert]; exact Set.finite_singleton _
  rw [hfin.encard_eq_coe_toFinset_card]
  norm_num

noncomputable def f : ℝ → ℝ := fun t => if t ∈ Set.Ico (0:ℝ) 2 then 0 else 1

def x : ℝ := 0.5

lemma fx_zero : f x = (0 : ℝ) := by
  unfold f x
  have h : (0.5 : ℝ) ∈ Set.Ico (0:ℝ) 2 := ⟨by norm_num, by norm_num⟩
  simp [h]

lemma preimage_f : f ⁻¹' {f x} = Set.Ico (0:ℝ) 2 := by
  rw [fx_zero]
  ext t; simp [f]

lemma mu_preimage : μ (f ⁻¹' {f x}) = (2 : ℝ≥0∞) := by
  rw [preimage_f]; exact mu_Ico_02

lemma sigmaClass_eq : equivalenceClass (sigmaAlgebraOf m) x = Set.Ico (0:ℝ) 1 := by
  unfold equivalenceClass sigmaAlgebraOf x
  ext y
  constructor
  · intro h
    have h_meas : MeasurableSet[m] (Set.Ico (0:ℝ) 1) := measurable_Ico_01
    have hxy := h (Set.Ico (0:ℝ) 1) h_meas
    have hx : (0.5 : ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact hxy.mp hx
  · intro hy s hs
    unfold m at hs
    refine @MeasurableSpace.generateFrom_induction ℝ
      {Set.Ico (0:ℝ) 1, Set.Ico 1 2, Set.Ico 2 3, Set.Ico 3 4}
      (fun t _ => ((0.5 : ℝ) ∈ t ↔ y ∈ t)) ?_ ?_ ?_ ?_ s hs
    · intro t ht _hmeas
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with (rfl|rfl|rfl|rfl)
      · have hx' : (0.5 : ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
        exact ⟨fun _ => hy, fun _ => hx'⟩
      · have hy' : y ∉ Set.Ico (1:ℝ) 2 := by
          rcases hy with ⟨hy1, hy2⟩; intro h; rcases h with ⟨h1, h2⟩; linarith
        have hx' : (0.5 : ℝ) ∉ Set.Ico (1:ℝ) 2 := by norm_num
        simp [hy', hx']
      · have hy' : y ∉ Set.Ico (2:ℝ) 3 := by
          rcases hy with ⟨hy1, hy2⟩; intro h; rcases h with ⟨h1, h2⟩; linarith
        have hx' : (0.5 : ℝ) ∉ Set.Ico (2:ℝ) 3 := by norm_num
        simp [hy', hx']
      · have hy' : y ∉ Set.Ico (3:ℝ) 4 := by
          rcases hy with ⟨hy1, hy2⟩; intro h; rcases h with ⟨h1, h2⟩; linarith
        have hx' : (0.5 : ℝ) ∉ Set.Ico (3:ℝ) 4 := by norm_num
        simp [hy', hx']
    · simp
    · intro t _ ih
      rcases ih with ⟨ih1, ih2⟩
      constructor
      · intro hx_not_mem
        rw [mem_compl_iff]
        intro hy_mem
        apply hx_not_mem
        exact ih2 hy_mem
      · intro hy_not_mem
        rw [mem_compl_iff]
        intro hx_mem
        apply hy_not_mem
        exact ih1 hx_mem
    · intro f' _ ih
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, (ih n).mp hn⟩
      · rintro ⟨n, hn⟩; exact ⟨n, (ih n).mpr hn⟩

lemma mu_sigmaClass : μ (equivalenceClass (sigmaAlgebraOf m) x) = (1 : ℝ≥0∞) := by
  rw [sigmaClass_eq]; exact mu_Ico_01

/-- Extropy = log(μ(univ) / μ(f⁻¹({f x}))) = log(4/2). -/
example : extropy m x f μ = ENNReal.log ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) := by
  unfold extropy
  rw [show functionalEquivalenceClass x f = f ⁻¹' {f x} from rfl, mu_preimage, mu_univ]

/-- Intropy = log(μ(f⁻¹({f x})) / μ(equivalence class)) = log(2/1). -/
example : intropy m x f μ = ENNReal.log ((2 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold intropy
  rw [show functionalEquivalenceClass x f = f ⁻¹' {f x} from rfl, mu_preimage, mu_sigmaClass]

/-- Total entropy = log(μ(univ) / μ(equivalence class)) = log(4/1). -/
example : entropy m x μ = ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold entropy
  rw [mu_sigmaClass, mu_univ]

/-- Conservation of total entropy: intropy + extropy = entropy. -/
example : intropy m x f μ + extropy m x f μ = entropy m x μ := by
  apply intropy_plus_extropy_equals_entropy
  rw [mu_preimage]; simp

/-- Extropy is non-negative. -/
example : 0 ≤ extropy m x f μ := by
  apply extropy_nonneg
  show μ ≠ 0
  intro h
  have huniv : μ Set.univ = (4 : ℝ≥0∞) := mu_univ
  rw [h] at huniv
  simp at huniv

/-- Intropy is non-negative (since μ(f⁻¹({f x})) / μ(equiv class) = 2/1 ≥ 1). -/
example : 0 ≤ intropy m x f μ := by
  apply intropy_nonneg
  rw [preimage_f, mu_Ico_02, mu_sigmaClass]
  norm_num

/-!
### Boosted Frame: Space-Like Observable `f_space`

The "boosted" observable groups alternating cells {Ico 0 1, Ico 2 3} vs
{Ico 1 2, Ico 3 4}, analogous to a Lorentz boost that mixes time and space.
-/

lemma measurable_Ico_23 : MeasurableSet[m] (Set.Ico (2:ℝ) 3) :=
  MeasurableSpace.measurableSet_generateFrom (by simp)

lemma measurable_Ico_34 : MeasurableSet[m] (Set.Ico (3:ℝ) 4) :=
  MeasurableSpace.measurableSet_generateFrom (by simp)

lemma measurable_Ico_01_union_Ico_23 :
    MeasurableSet[m] (Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3) :=
  MeasurableSet.union measurable_Ico_01 measurable_Ico_23

lemma mu_Ico_01_union_Ico_23 :
    μ (Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3) = (2 : ℝ≥0∞) := by
  unfold μ
  have h := @Measure.map_apply (Fin 4) ℝ _ m Measure.count g g_measurable
    (Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3) measurable_Ico_01_union_Ico_23
  rw [h]
  have h_preimage : g ⁻¹' (Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3) = {(0 : Fin 4), 2} := by
    ext i; fin_cases i <;> simp [g] <;> norm_num
  rw [h_preimage, Measure.count_apply (measurable_pair_fin4 0 2)]
  have hfin : ({0, 2} : Set (Fin 4)).Finite := by
    rw [Set.finite_insert]; exact Set.finite_singleton _
  rw [hfin.encard_eq_coe_toFinset_card]
  norm_num

/-- Space-like observable (the "boosted frame"). -/
noncomputable def f_space : ℝ → ℝ := fun t =>
  if t ∈ Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3 then 0 else 1

lemma f_space_x_zero : f_space x = (0 : ℝ) := by
  unfold f_space x
  have h : (0.5 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3 :=
    Or.inl ⟨by norm_num, by norm_num⟩
  simp [h]

lemma preimage_f_space : f_space ⁻¹' {f_space x} = Set.Ico (0:ℝ) 1 ∪ Set.Ico (2:ℝ) 3 := by
  rw [f_space_x_zero]
  ext t
  simp only [mem_preimage, mem_singleton_iff, f_space]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma mu_preimage_f_space : μ (f_space ⁻¹' {f_space x}) = (2 : ℝ≥0∞) := by
  rw [preimage_f_space]; exact mu_Ico_01_union_Ico_23

/-- Conservation for the space-like (boosted) observable: log 2 + log 2 = log 4. -/
example : intropy m x f_space μ + extropy m x f_space μ = entropy m x μ := by
  apply intropy_plus_extropy_equals_entropy
  rw [mu_preimage_f_space]; simp

/-- Intropy in the boosted frame = log(2/1) = log 2. -/
example : intropy m x f_space μ = ENNReal.log ((2 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold intropy
  rw [show functionalEquivalenceClass x f_space = f_space ⁻¹' {f_space x} from rfl,
    mu_preimage_f_space, mu_sigmaClass]

/-- Extropy in the boosted frame = log(4/2) = log 2. -/
example : extropy m x f_space μ = ENNReal.log ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) := by
  unfold extropy
  rw [show functionalEquivalenceClass x f_space = f_space ⁻¹' {f_space x} from rfl,
    mu_preimage_f_space, mu_univ]

/-!
### Maximal Information: Cell-Resolving Observable `f_cell`

Distinguishes each of the 4 cells individually — the finest possible observable
compatible with the σ-algebra `m`.
-/

noncomputable def f_cell : ℝ → ℝ := fun t =>
  if t ∈ Set.Ico (0:ℝ) 1 then 0
  else if t ∈ Set.Ico (1:ℝ) 2 then 1
  else if t ∈ Set.Ico (2:ℝ) 3 then 2
  else 3

lemma f_cell_x_zero : f_cell x = (0 : ℝ) := by
  unfold f_cell x
  have h : (0.5 : ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  simp [h]

lemma preimage_f_cell : f_cell ⁻¹' {f_cell x} = Set.Ico (0:ℝ) 1 := by
  rw [f_cell_x_zero]
  ext t
  simp only [mem_preimage, mem_singleton_iff, f_cell]
  by_cases h0 : t ∈ Set.Ico (0:ℝ) 1
  · simp [h0]
  · by_cases h1 : t ∈ Set.Ico (1:ℝ) 2
    · simp [h0, h1]
    · by_cases h2 : t ∈ Set.Ico (2:ℝ) 3
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]

lemma mu_preimage_f_cell : μ (f_cell ⁻¹' {f_cell x}) = (1 : ℝ≥0∞) := by
  rw [preimage_f_cell]; exact mu_Ico_01

/-- Conservation for the cell-resolving observable: 0 + log 4 = log 4. -/
example : intropy m x f_cell μ + extropy m x f_cell μ = entropy m x μ := by
  apply intropy_plus_extropy_equals_entropy
  rw [mu_preimage_f_cell]; simp

/-- Intropy = log(1/1) = 0  (all entropy is "outside" the functional class). -/
example : intropy m x f_cell μ = ENNReal.log ((1 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold intropy
  rw [show functionalEquivalenceClass x f_cell = f_cell ⁻¹' {f_cell x} from rfl,
    mu_preimage_f_cell, mu_sigmaClass]

/-- Extropy = log(4/1) = log 4. -/
example : extropy m x f_cell μ = ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold extropy
  rw [show functionalEquivalenceClass x f_cell = f_cell ⁻¹' {f_cell x} from rfl,
    mu_preimage_f_cell, mu_univ]

/-!
### Minimal Information: Constant Observable `f_const`

Lumps all events together — the coarsest possible observable.
-/

noncomputable def f_const : ℝ → ℝ := fun _ => 0

lemma preimage_f_const : f_const ⁻¹' {f_const x} = Set.univ := by
  ext t; simp [f_const]

lemma mu_preimage_f_const : μ (f_const ⁻¹' {f_const x}) = (4 : ℝ≥0∞) := by
  rw [preimage_f_const]; exact mu_univ

/-- Conservation for the constant observable: log 4 + 0 = log 4. -/
example : intropy m x f_const μ + extropy m x f_const μ = entropy m x μ := by
  apply intropy_plus_extropy_equals_entropy
  rw [mu_preimage_f_const]; simp

/-- Intropy = log(4/1) = log 4  (all entropy is "inside" the functional class). -/
example : intropy m x f_const μ = ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold intropy
  rw [show functionalEquivalenceClass x f_const = f_const ⁻¹' {f_const x} from rfl,
    mu_preimage_f_const, mu_sigmaClass]

/-- Extropy = log(4/4) = 0. -/
example : extropy m x f_const μ = ENNReal.log ((4 : ℝ≥0∞) / (4 : ℝ≥0∞)) := by
  unfold extropy
  rw [show functionalEquivalenceClass x f_const = f_const ⁻¹' {f_const x} from rfl,
    mu_preimage_f_const, mu_univ]

/-!
### Invariance of Total Entropy Across All Observables

`entropy m x μ` does not depend on the observable `f` — it is the same log 4
in all four "frames" (`f`, `f_space`, `f_cell`, `f_const`). This is the direct
analogue of the Lorentz invariance of the spacetime interval Δs².
-/

/-- Entropy is log(4/1) = log 4, identical for every observable. -/
example : entropy m x μ = ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
  unfold entropy
  rw [mu_sigmaClass, mu_univ]

end ContinuousMinkowskiSpacetimeExample

end Test


end Entropy
