/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.RealEntropy
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Atomic measures: making every point visible to entropy

The vacuity theorem (`extropy_primeReveal_eq_top`) shows that under Lebesgue
measure the primeReveal extropy is `⊤` for every `x` with nonempty spectrum —
Lebesgue measure is **point-blind**: `μ({x}) = 0` for every non-atomic `μ`, so
no almost-everywhere argument can ever see the specific point `e−2`.

This file formalizes the abstract framework for the strategic alternative:
**atomic measures with all-positive weights** (probability mass functions).
Under such a measure every point is an atom, every functional equivalence
class has positive measure, and the extropy is **finite** — non-vacuous.

The canonical instantiation on computable reals weights each real by its
program length (Solomonoff/Levin universal semimeasure); Kolmogorov complexity
is not yet in mathlib, so we prove the abstract framework here and leave the
instantiation as future work.  Combined with `extropy_le_of_refines` (already
in `RealEntropy`), the extropy sequence along any refining filtration is
finite at every stage and nondecreasing — a well-behaved signal, unlike the
constant `⊤` under Lebesgue measure.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false

namespace AtomicEntropy

open Set MeasureTheory ENNReal
open Entropy.Defs

/-- `ENNReal.log` of a finite nonzero value is finite (never `⊤`). -/
lemma log_ne_top {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxT : x ≠ ⊤) : x.log ≠ ⊤ := by
  unfold ENNReal.log
  simp [hx0, hxT]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- The PMF measure of the whole space is 1. -/
lemma toMeasure_univ (p : PMF α) : p.toMeasure Set.univ = 1 := by
  rw [PMF.toMeasure_apply p MeasurableSet.univ]
  simp [PMF.tsum_coe p]

/-- Every singleton has measure exactly its weight. -/
lemma toMeasure_singleton (p : PMF α) (a : α) : p.toMeasure {a} = p a :=
  PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)

/-- Every functional equivalence class contains its point, hence has measure at
least the point's weight. -/
lemma fiber_measure_ge_weight (p : PMF α) (x : α) (f : α → β) :
    p x ≤ p.toMeasure (functionalEquivalenceClass x f) := by
  have hsub : {x} ⊆ functionalEquivalenceClass x f := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    simp [functionalEquivalenceClass]
  calc
    p x = p.toMeasure {x} := (toMeasure_singleton p x).symm
    _ ≤ p.toMeasure (functionalEquivalenceClass x f) := measure_mono hsub

omit [MeasurableSingletonClass α] in
/-- The PMF measure is finite on every set (it is a probability measure). -/
lemma toMeasure_ne_top (p : PMF α) (s : Set α) : p.toMeasure s ≠ ⊤ := by
  have h : p.toMeasure s < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ s)) (by rw [toMeasure_univ p]; norm_num)
  exact ne_of_lt h

/-- **Atomic measures are non-vacuous.** Under a PMF measure with all-positive
weights, the extropy of any observable at any point is finite (`≠ ⊤`) — in
contrast to Lebesgue measure, where `extropy_primeReveal_eq_top` shows the
primeReveal extropy is `⊤` for every `x` with nonempty spectrum.  Together with
`extropy_le_of_refines` (RealEntropy), the extropy sequence along any refining
filtration is finite at every stage and nondecreasing. -/
theorem extropy_ne_top_of_positive_pmf (p : PMF α) (hpos : ∀ a, p a ≠ 0) (x : α) (f : α → β) :
    extropy (inferInstance : MeasurableSpace α) x f p.toMeasure ≠ ⊤ := by
  unfold extropy
  have huniv : p.toMeasure Set.univ = 1 := toMeasure_univ p
  have hfiber : p x ≤ p.toMeasure (functionalEquivalenceClass x f) :=
    fiber_measure_ge_weight p x f
  have hle : p.toMeasure Set.univ / p.toMeasure (functionalEquivalenceClass x f) ≤ (p x)⁻¹ := by
    rw [huniv, one_div]
    exact ENNReal.inv_le_inv.mpr hfiber
  have hfin : p.toMeasure Set.univ / p.toMeasure (functionalEquivalenceClass x f) ≠ ⊤ := by
    intro htop
    have hinvtop : (p x)⁻¹ = ⊤ := top_unique (htop ▸ hle)
    have hcontra : p x = 0 := by
      by_contra! hx
      have hne : (p x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hx
      rw [hinvtop] at hne
      exact hne rfl
    exact hpos x hcontra
  have hd_fin : p.toMeasure (functionalEquivalenceClass x f) ≠ ⊤ := toMeasure_ne_top p _
  have hne0 : p.toMeasure Set.univ / p.toMeasure (functionalEquivalenceClass x f) ≠ 0 := by
    rw [huniv, one_div, ENNReal.inv_ne_zero]
    exact hd_fin
  exact log_ne_top hne0 hfin

end AtomicEntropy
