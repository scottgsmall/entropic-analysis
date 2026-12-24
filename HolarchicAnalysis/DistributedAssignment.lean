/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.EntropyAIInformation
import HolarchicAnalysis.EntropyAIUtility

/-!
# Information and normalized cost for distributed task assignment

A finite task instance `ω` is drawn from `p : PMF Ω`. The target `T` describes
what the assignment must accomplish, `L` is locally observed information, and
`G` is additional global information. Local and global assignments are deterministic
decoders of those observations.

The information results reuse `EntropyAI.mutualInformation_postprocess_le` and the
measure-theoretic extropy refinement theorem. Cost results keep expected utility,
execution cost, and assignment overhead separate. All costs are scalar values in
normalized common units; the module does not derive hardware costs from entropy.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical

namespace DistributedAssignment

open EntropyAI

variable {Ω Task Local Global Worker : Type*}

/-! ## Public API: observations and assignments -/

/-- Join local and additional global observations into one observable. -/
def augmentedObservation (L : Ω → Local) (G : Ω → Global) : Ω → Local × Global :=
  fun ω => (L ω, G ω)

/-- A local assignment is deterministic post-processing of local observations. -/
def localAssignment (L : Ω → Local) (decode : Local → Worker) : Ω → Worker :=
  decode ∘ L

/-- A global assignment is deterministic post-processing of augmented observations. -/
def globalAssignment (L : Ω → Local) (G : Ω → Global)
    (decode : Local × Global → Worker) : Ω → Worker :=
  decode ∘ augmentedObservation L G

section Information

variable [Fintype Ω] [Fintype Task] [Fintype Local] [Fintype Global] [Fintype Worker]

/-- A local assignment cannot contain more target information than local observation. -/
lemma mutualInformation_localAssignment_le (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (decode : Local → Worker) :
    mutualInformation p T (localAssignment L decode) ≤ mutualInformation p T L := by
  exact mutualInformation_postprocess_le p T L decode

/-- Projecting augmented observations back to local observations cannot increase
target information. Equivalently, local observation is no more informative than
the augmented pair. -/
lemma mutualInformation_localObservation_le_augmented (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) :
    mutualInformation p T L ≤ mutualInformation p T (augmentedObservation L G) := by
  have h := mutualInformation_postprocess_le p T (augmentedObservation L G) Prod.fst
  simpa [augmentedObservation, Function.comp_def] using h

omit [Fintype Local] [Fintype Global] in
/-- Augmenting an observation cannot reduce its expected surprisal. -/
lemma expectedSurprisal_localObservation_le_augmented (p : PMF Ω)
    (L : Ω → Local) (G : Ω → Global) :
    expectedSurprisal p L ≤ expectedSurprisal p (augmentedObservation L G) := by
  exact expectedSurprisal_le_expectedSurprisal_of_refines' p ⟨Prod.fst, rfl⟩

/-- A local assignment is also bounded by the information in augmented observation. -/
lemma mutualInformation_localAssignment_le_augmented (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) (decode : Local → Worker) :
    mutualInformation p T (localAssignment L decode) ≤
      mutualInformation p T (augmentedObservation L G) := by
  exact (mutualInformation_localAssignment_le p T L decode).trans
    (mutualInformation_localObservation_le_augmented p T L G)

/-- A global assignment cannot contain more target information than the augmented
observation from which it is decoded. -/
lemma mutualInformation_globalAssignment_le_augmented (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) (decode : Local × Global → Worker) :
    mutualInformation p T (globalAssignment L G decode) ≤
      mutualInformation p T (augmentedObservation L G) := by
  exact mutualInformation_postprocess_le p T (augmentedObservation L G) decode

/-- Information gained by augmenting local observation `L` with global observation
`G`. This direct definition equals conditional mutual information `I(T; G | L)`
by the standard finite chain rule, without requiring a new conditional-entropy API. -/
def augmentedInformationGain (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) : ℝ :=
  mutualInformation p T (augmentedObservation L G) - mutualInformation p T L

/-- Additional global observation cannot decrease target information. -/
lemma augmentedInformationGain_nonneg (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) :
    0 ≤ augmentedInformationGain p T L G := by
  exact sub_nonneg.mpr (mutualInformation_localObservation_le_augmented p T L G)

end Information

section MeasureTheoreticExtropy

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- On a finite measurable task space, expected repository extropy of a local
assignment is at most that of its local observation. The hypothesis requires
`0 < outputProb p L (L ω)` for **every** `ω`, including zero-probability points;
this is stronger than positivity only on positive-mass realized fibers. -/
lemma expectedExtropy_localAssignment_le (p : PMF Ω)
    (L : Ω → Local) (decode : Local → Worker)
    (hpos : ∀ ω, 0 < outputProb p L (L ω)) :
    expectedExtropy p (localAssignment L decode) ≤ expectedExtropy p L := by
  exact expectedExtropy_le_expectedExtropy_of_refines p ⟨decode, rfl⟩ hpos

end MeasureTheoreticExtropy

/-! ## Public API: utility, execution savings, and overhead -/

/-- Assignment-specific overhead for one strategy run, or amortized overhead per
task, in normalized common cost units. Batch overhead must be amortized before use. -/
structure AssignmentOverhead where
  assignment : ℝ
  communication : ℝ
  synchronization : ℝ

/-- Total assignment overhead. Components remain available for hardware-aware
refinements instead of being hidden inside an information measure. -/
def totalOverhead (c : AssignmentOverhead) : ℝ :=
  c.assignment + c.communication + c.synchronization

/-- Nonnegative physical overhead components imply nonnegative total overhead.
The algebraic cost results themselves do not require this hypothesis. -/
lemma totalOverhead_nonneg (c : AssignmentOverhead)
    (ha : 0 ≤ c.assignment) (hc : 0 ≤ c.communication) (hs : 0 ≤ c.synchronization) :
    0 ≤ totalOverhead c := by
  unfold totalOverhead
  linarith

/-- A strategy separates its assignment observable from per-task utility and
execution cost. The one-shot model prices one task run; overhead is per run or
amortized per task. All quantities must use normalized common units before subtraction.
The assignment field records the decoded observable; applications must ensure that
the utility and cost fields price that assignment, since cost algebra does not inspect it. -/
structure AssignmentStrategy (Ω Worker : Type*) where
  assignment : Ω → Worker
  utility : Ω → ℝ
  executionCost : Ω → ℝ
  overhead : AssignmentOverhead

section Cost

variable [Fintype Ω]

/-- Expected per-task utility of a strategy. -/
def expectedAssignmentUtility (p : PMF Ω) (s : AssignmentStrategy Ω Worker) : ℝ :=
  expectedUtility p s.utility

/-- Expected per-task execution cost, excluding assignment overhead. -/
def expectedExecutionCost (p : PMF Ω) (s : AssignmentStrategy Ω Worker) : ℝ :=
  expectedUtility p s.executionCost

/-- Pointwise nonnegative execution costs have nonnegative expectation. -/
lemma expectedExecutionCost_nonneg (p : PMF Ω) (s : AssignmentStrategy Ω Worker)
    (h : ∀ ω, 0 ≤ s.executionCost ω) : 0 ≤ expectedExecutionCost p s := by
  exact expectedUtility_nonneg p h

/-- Expected per-run utility minus execution cost and amortized assignment overhead. -/
def netValue (p : PMF Ω) (s : AssignmentStrategy Ω Worker) : ℝ :=
  expectedAssignmentUtility p s - expectedExecutionCost p s - totalOverhead s.overhead

/-- Net benefit of replacing `baseline` by `distributed`; positive values favor adoption. -/
def netBenefit (p : PMF Ω) (baseline distributed : AssignmentStrategy Ω Worker) : ℝ :=
  netValue p distributed - netValue p baseline

/-- Utility gained by replacing `baseline` by `distributed`. -/
def utilityGain (p : PMF Ω) (baseline distributed : AssignmentStrategy Ω Worker) : ℝ :=
  expectedAssignmentUtility p distributed - expectedAssignmentUtility p baseline

/-- Execution cost saved by replacing `baseline` by `distributed`. -/
def executionSavings (p : PMF Ω) (baseline distributed : AssignmentStrategy Ω Worker) : ℝ :=
  expectedExecutionCost p baseline - expectedExecutionCost p distributed

/-- Additional overhead incurred by replacing `baseline` by `distributed`. -/
def overheadIncrement (baseline distributed : AssignmentStrategy Ω Worker) : ℝ :=
  totalOverhead distributed.overhead - totalOverhead baseline.overhead

/-- Net benefit is utility gain plus execution savings minus incremental overhead. -/
lemma netBenefit_eq (p : PMF Ω) (baseline distributed : AssignmentStrategy Ω Worker) :
    netBenefit p baseline distributed =
      utilityGain p baseline distributed + executionSavings p baseline distributed -
        overheadIncrement baseline distributed := by
  unfold netBenefit netValue utilityGain executionSavings overheadIncrement
  ring

/-- Adoption has positive net benefit exactly when utility gain plus execution
savings strictly exceeds incremental overhead. -/
lemma positive_netBenefit_iff (p : PMF Ω) (baseline distributed : AssignmentStrategy Ω Worker) :
    0 < netBenefit p baseline distributed ↔
      overheadIncrement baseline distributed <
        utilityGain p baseline distributed + executionSavings p baseline distributed := by
  rw [netBenefit_eq]
  constructor <;> intro h <;> linarith

end Cost

/-! ## Public API: conditional information-cost threshold -/

section InformationCostThreshold

variable [Fintype Ω] [Fintype Task] [Fintype Local] [Fintype Global]

/-- For one strategy comparison and one specified information gain `ΔI`, if execution
savings and incremental overhead satisfy the stated bounds, net benefit is bounded by
utility gain plus `(β - κ) * ΔI`. The coefficients are instance-specific real bounds,
not general per-nat rates. The cost hypotheses are not consequences of entropy, and
the assignment field is not inspected by this algebra. -/
lemma netBenefit_le_of_information_cost_bounds (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) (baseline distributed : AssignmentStrategy Ω Worker)
    (β κ : ℝ)
    (hsavings : executionSavings p baseline distributed ≤
      β * augmentedInformationGain p T L G)
    (hoverhead : κ * augmentedInformationGain p T L G ≤ overheadIncrement baseline distributed) :
    netBenefit p baseline distributed ≤ utilityGain p baseline distributed +
      (β - κ) * augmentedInformationGain p T L G := by
  rw [netBenefit_eq]
  linarith

/-- When utility does not improve and `β ≤ κ`, the assumed bounds imply nonpositive
net benefit for the compared strategies relative to the specified `ΔI`. The sign
argument uses proved nonnegativity of information gain. To interpret this as a bound
for global assignment, separately establish that the strategy's utility and cost
fields price a global decoder of `L` and `G`, and that the cost hypotheses hold for it. -/
lemma netBenefit_nonpos_of_information_cost_dominates (p : PMF Ω) (T : Ω → Task)
    (L : Ω → Local) (G : Ω → Global) (baseline distributed : AssignmentStrategy Ω Worker)
    (β κ : ℝ) (hutility : utilityGain p baseline distributed ≤ 0) (hβκ : β ≤ κ)
    (hsavings : executionSavings p baseline distributed ≤
      β * augmentedInformationGain p T L G)
    (hoverhead : κ * augmentedInformationGain p T L G ≤ overheadIncrement baseline distributed) :
    netBenefit p baseline distributed ≤ 0 := by
  have hbound := netBenefit_le_of_information_cost_bounds p T L G baseline distributed β κ
    hsavings hoverhead
  have hinfo : 0 ≤ augmentedInformationGain p T L G :=
    augmentedInformationGain_nonneg p T L G
  have hscale : (β - κ) * augmentedInformationGain p T L G ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβκ) hinfo
  linarith

end InformationCostThreshold

end DistributedAssignment
