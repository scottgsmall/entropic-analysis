# AI Entropy Efficiency: Training and Inference

**Scott G. Small**  
Prepared with **Mistral Vibe**, Mistral AI, including independent agent review.

Date: 2026-12-23 · Status: **[Formal]** Lean-checked in Lean · **[Computational]** cross-checked with NumPy · **[Known]** standard information theory not reproved here · **[Interpretation]** modeling guidance · **[Corrected]** misleading efficiency readings rejected

## Scope

This paper applies the repository's measure-theoretic entropy to
(A) AI training efficiency and (B) AI inference efficiency, minimizing logical
FLOP and memory-operation counts while accomplishing tasks. It defines the measure
space, proves the finite-probability bridge to Shannon information, separates
utility from information, and provides both a worked example and a held-out
evaluation harness. It does not yet establish physical hardware savings or
real-model optimization performance.

Files:

- `HolarchicAnalysis/EntropyAI.lean` — general definitions and theorems.
- `HolarchicAnalysis/EntropyAIUtility.lean` — expected utility, marginal utility,
  and componentwise Pareto cost ordering.
- `HolarchicAnalysis/EntropyAIInformation.lean` — finite MI nonnegativity,
  symmetry, and precisely scoped deterministic processing results.
- `HolarchicAnalysis/EntropyAIExample.lean` — exact four-task Lean example.
- `scripts/ai_entropy_toy_model.py` — vectorized numerical cross-check with closed-form anchors.
- `scripts/ai_heldout_benchmark.py` — group-disjoint held-out evaluation harness.
- `results/ai_entropy_toy_model.txt` — toy numerical output.
- `results/ai_heldout_benchmark.txt` — explicitly labeled smoke-test output.

## 1. The measure space [Interpretation]

### Task space and σ-algebra

Let `Ω` be a **finite set of task instances**. A task instance contains the
input/context and its reference target; for open-ended tasks it can also contain
a task identifier and a utility weight. Use the **discrete σ-algebra**, so every
subset of `Ω` is measurable and every task instance is visible.

This is deliberately not Lebesgue measure on model parameters. Parameters are
deterministic once the dataset, architecture, and training seed are fixed. The
randomness relevant to evaluation is the choice of task instance.

### Measure

Let `p : PMF Ω` be the **empirical task PMF**, estimated from a representative
validation set. Write `prob p ω = (p ω).toReal`. For stochastic training, extend
`Ω` to include the dataset and seed; for ordinary held-out evaluation, the task
PMF alone is sufficient.

### Observables

An observable `f : Ω → A` can be:

- a tokenizer or feature map;
- a target map `Y : Ω → A`;
- a model prediction `Ŷ : Ω → B`;
- a pair `(Y, Ŷ)`;
- a feature map at a particular training stage.

Thus training stages are modeled as changing observables on one fixed task
space, not as changing the underlying measure.

## 2. Extropy becomes surprisal and Shannon entropy [Formal]

For an observable `f`, define its output distribution by

```text
q_f(a) = Σ_{ω : f ω = a} prob p ω.
```

On a positive-probability fiber, the repository's definition gives

```text
extropy p ω f = log (1 / q_f(f ω)) = -log q_f(f ω).
```

This is exactly pointwise **surprisal** in nats. Lean:
`extropy_toReal_eq_surprisal`.

Taking the expectation over the empirical task PMF gives

```text
E_p[extropy p ω f] = Σ_ω prob p ω · (-log q_f(f ω))
                   = -Σ_a q_f(a) log q_f(a)
                   = H(q_f).
```

Lean:

- `expectedExtropy_eq_expectedSurprisal`;
- `expectedSurprisal_eq_shannonEntropy`;
- `expectedExtropy_eq_shannonEntropy`.

The expected-surprisal/Shannon identity is unconditional on a finite task space.
The theorems that start from repository `extropy` assume
`∀ ω, 0 < outputProb p f (f ω)`, so every realized fiber has positive probability.
This is automatic for an all-positive PMF; zero-probability task instances can
instead be removed from `Ω`.

**Consequence.** Under that positivity hypothesis, the repository's extropy
framework and ordinary finite Shannon information theory coincide on this AI
task model. No new numerical entropy approximation is needed.

## 3. Information is not task utility [Corrected]

Raw extropy must **not** be maximized as a proxy for model quality. A prediction
on a rare task can have high surprisal and still be wrong. The formalization
therefore separates three quantities:

1. **Information revealed:** extropy/surprisal, Shannon entropy, and mutual
   information.
2. **Task utility:** exact-match accuracy or an explicitly chosen task-weighted
   utility. Mutual information is **not** included here.
3. **Physical work:** FLOPs, memory reads, and memory writes.

### Accuracy [Formal]

```text
accuracy p Y Ŷ = Σ_ω if Y ω = Ŷ ω then prob p ω else 0.
```

Lean proves `accuracy_nonneg`, `accuracy_le_one`, and `accuracy_perfect`.

### Mutual information is not correctness [Formal counterexample]

```text
I(Y; Ŷ) = H(Y) + H(Ŷ) - H(Y, Ŷ).
```

Lean definition: `mutualInformation`. Proved checks:

- `mutualInformation_const`: a constant prediction delivers zero information;
- `mutualInformation_perfect`: a perfect prediction delivers exactly `H(Y)`;
- **`mutualInformation_comp_injective`: every injective recoding of `Y` also
  delivers exactly `H(Y)`**.

`EntropyAIInformation.lean` additionally proves finite-MI nonnegativity and
symmetry directly from the joint distribution and a finite Gibbs inequality.
It also proves general deterministic post-processing,
`I(Y; g ∘ Ŷ) ≤ I(Y; Ŷ)`, for arbitrary finite observables. Stochastic Markov
kernels are not covered.

The third result is a warning, not just an endpoint. If `Ŷ = flip(Y)` for a
binary label flip, then `Ŷ` is always wrong, so accuracy is zero, yet
`I(Y; Ŷ) = H(Y)`. `EntropyAIExample.lean` Lean-checks both facts for its
`alwaysWrong` model. Therefore MI/cost is an **information diagnostic**, never a
stand-alone task-efficiency metric.

General stochastic data processing remains future work **[Known]**. The
formal deterministic results and their exact scope are stated in
`EntropyAIInformation.lean` rather than being implied by the toy example.

## 4. Cost and efficiency [Formal definitions]

`ComputeCost` records three separate counters:

```text
C = (FLOPs, memoryReads, memoryWrites).
```

`totalCost` forms a scalar sum only after the units have been normalized.
Hardware comparisons should always report the three components as well.

```text
efficiency value C = value / totalCost C.
```

Lean proves nonnegativity under nonnegative inputs and
`efficiency_le_of_totalCost_le`: for nonnegative `value`, positive
`totalCost cheap`, and `totalCost cheap ≤ totalCost expensive`, lower cost cannot
reduce efficiency. Lean's division-by-zero convention maps `value / 0` to `0`;
zero cost is not treated as infinite efficiency, and cost comparisons assume a
positive denominator.

Specializations:

- `informationEfficiency = I(Y; Ŷ) / inferenceCost` — information per cost, not
  task utility per cost;
- `accuracyEfficiency = accuracy / inferenceCost` — exact-match utility per cost;
- `expectedUtilityEfficiency = expectedUtility / inferenceCost` — task-weighted
  utility per cost, proved in `EntropyAIUtility.lean`;
- `trainingInformationEfficiency =
  (I(Y; Ŷ_after) - I(Y; Ŷ_before)) / trainingCost` — an information-gain
  diagnostic, not necessarily a utility gain;
- `marginalTrainingUtilityEfficiency =
  (EU_after - EU_before) / trainingCost` — marginal task-utility gain per cost.

Training information and utility gains can be negative; the definitions do not
hide that possibility. `EntropyAIUtility.lean` also proves componentwise Pareto
cost dominance and the corresponding efficiency ordering.

### Landauer correction [Corrected]

Landauer's principle bounds the heat dissipated by **erasing** a bit: at least
`k_B T ln 2`. It does **not** automatically assign that cost to every memory
read or write. The held-out harness records **logical operation counts** under
fixed rules, not DRAM traffic or hardware performance-counter measurements.
Joules and physical memory traffic require a hardware-specific model and
measurements.

## 5. Training as refinement: what is and is not proved [Formal]

Write `Refines f g` when `g = h ∘ f`: the finer observable `f` determines the
coarser observable `g`. Lean proves:

- `outputProb_le_outputProb_of_refines`;
- `surprisal_le_surprisal_of_refines`;
- `expectedSurprisal_le_expectedSurprisal_of_refines`;
- `expectedExtropy_le_expectedExtropy_of_refines`;
- `extropy_le_extropy_of_refines`.

So refinement increases expected revealed information. The expected-surprisal
and expected-extropy versions assume positive probability on every realized fiber
of the finer observable; the pointwise repository-extropy version is
unconditional. It does **not** follow that accuracy or target mutual information
increases. Actual gradient training also need not produce nested observables.
Refinement is a useful special case, not a universal model of learning.
`marginalTrainingUtilityEfficiency` therefore evaluates utility gain directly
instead of inferring it from information refinement.

## 6. Four-task worked example [Formal + Computational]

Four tasks are equally likely. Targets are `[0,0,1,1]`. The predictors are:

| Model | Predictions | FLOP score | Read score | Write score | Total score |
|---|---|---:|---:|---:|---:|
| Constant baseline | `[0,0,0,0]` | 1 | 0 | 0 | 1 |
| Small model | `[0,1,1,1]` | 3 | 1 | 0 | 4 |
| Perfect model | `[0,0,1,1]` | 15 | 3 | 2 | 20 |
| Always-wrong flip | `[1,1,0,0]` | 1 | 0 | 0 | 1 |

For this toy only, each counter has normalized weight one. These are arbitrary
score units, **not physical joules or measured hardware efficiencies**.

Lean verifies exact accuracies `1/2`, `3/4`, `1`, and `0`; the constant, perfect,
and injective-recoding mutual-information theorems; and both strict
accuracy-efficiency orderings

```text
accuracyEfficiency small smallCost
  < accuracyEfficiency baseline baselineCost
accuracyEfficiency perfect largeCost
  < accuracyEfficiency small smallCost.
```

It also proves that `alwaysWrong` has accuracy zero and mutual information
exactly `expectedSurprisal uniformFour target`.

The NumPy cross-check gives:

| Model | Accuracy | MI (nats) | Accuracy/cost | MI/cost |
|---|---:|---:|---:|---:|
| Constant baseline | 0.500000 | 0.000000000000 | 0.500000 | 0.000000000000 |
| Small model | 0.750000 | 0.215761554339 | 0.187500 | 0.053940388585 |
| Perfect model | 1.000000 | 0.693147180560 | 0.050000 | 0.034657359028 |
| Always-wrong flip | 0.000000 | 0.693147180560 | 0.000000 | 0.693147180560 |

The rankings are deliberately different:

- the **constant baseline** has the best accuracy/cost (`0.5`);
- the **small model** beats the perfect model on both ratios, but not on absolute
  accuracy;
- the **always-wrong flip** has the best MI/cost (`0.693147...`) despite zero
  accuracy.

Thus absolute utility, utility/cost, and information/cost are three different
objectives. MI/cost is useful only as a secondary diagnostic alongside an
explicit utility constraint.

Numerical consistency checks and closed-form anchors:

- maximum `|expected surprisal − Shannon entropy|`: `0`;
- maximum `|direct MI − entropy-identity MI|`: `5.551e-17`;
- small-model MI agrees with its explicit closed form `0.215761554339`;
- perfect and always-wrong MI both agree with `log 2`;
- all assertions passed. These are cross-checks, not independent proofs.

## 7. Held-out evaluation harness [Computational smoke test]

`scripts/ai_heldout_benchmark.py` provides the evaluation plumbing that the
four-task example lacks:

- group-disjoint train/validation/test splits with fixed seeds;
- utility weights frozen from training data only, or supplied explicitly with
  finite, nonnegative values and a positive finite scoring denominator;
- constant, majority, fixed-seed random, and nearest-centroid predictors;
- hand-checked logical FLOP/read/write counters and aggregate-cost efficiency;
- paired bootstrap intervals for utility differences and Wilson intervals for
  accuracy;
- dataset/split hashes and a componentwise Pareto frontier;
- external JSONL input through `--dataset`, with local paths and filenames
  omitted from reports;
- fail-closed process status when any inline self-check fails.

The included arithmetic dataset is only a **smoke test**. Its 35 unit tests and
eight inline counter checks pass, and repeated default runs are byte-identical.
The demo's nearest-centroid score of 0.75 versus 0.45 for majority on its small
test split is not evidence about real AI systems. Real model rankings require
an external dataset and utility rubric; physical costs require hardware
counters. Bootstrap and Wilson intervals describe split-level sampling noise,
not generalization guarantees. External reports can contain dataset-derived
label names and must be reviewed before publication.

## 8. Optimization procedure [Interpretation]

1. **Freeze a representative held-out task PMF.** Do not estimate efficiency on
   the training set alone.
2. **Choose the utility observable.** Use exact-match accuracy when there is a
   unique correct answer and a task-weighted utility for open-ended work. Use
   mutual information only as a secondary information diagnostic, never as a
   substitute for correctness or task utility.
3. **Measure work components separately.** Record training and inference FLOPs,
   memory reads, and memory writes. Normalize units only when a scalar ranking
   is required, and publish the normalization.
4. **Compute the Pareto frontier.** A candidate is dominated if another has at
   least as much utility and no more of any cost component, with one strict
   improvement.
5. **Rank undominated candidates by utility efficiency.** Apply minimum utility,
   latency, or accuracy constraints and require positive cost before comparing
   ratios. Do not select a model by MI/cost alone.
6. **For training, use marginal utility gain per cost.** Continue only while
   validation utility gain per additional training cost exceeds the chosen
   threshold. MI gain may be reported alongside it as a diagnostic.
7. **For tokenization, compare downstream utility per cost.** Token count alone
   is not utility. A tokenizer that produces more extropy can still produce a
   worse task model.

## 9. Limitations and next formal targets

- **[Known]** This finite model does not by itself provide generalization,
  sample-complexity, or optimization guarantees for neural networks.
- **[Formal]** Finite MI nonnegativity, symmetry, general deterministic
  post-processing, task-weighted expected utility, marginal training utility,
  and Pareto cost ordering are now proved.
- **[Formal gap]** General stochastic data processing and a bridge to
  mathlib's measure-theoretic `klDiv` remain future work.
- **[Computational]** Split-level bootstrap and Wilson intervals are implemented.
  Formal coverage, generalization, and sample-complexity guarantees remain open.
- **[Computational gap]** Evaluate an external held-out dataset with a frozen
  utility rubric and hardware-specific cost measurements.
- **[Interpretation]** A tokenizer/features refinement theorem concerns
  information about `Ω`, not necessarily information about the target `Y`.
- **[Corrected]** Mutual information is invariant under injective recodings;
  an always-wrong flip can therefore have maximal MI. Utility constraints are
  mandatory when using information-efficiency measurements.
- **[Corrected]** Do not infer joules from memory traffic without a hardware
  model; Landauer applies specifically to erasure.

Highest-value next step: evaluate a real held-out tokenizer/model comparison on
the workstation using the new harness, a frozen utility rubric, and measured
hardware costs. Keep information metrics as secondary diagnostics, not as
substitutes for task utility.

## Verification commands

```bash
lake build HolarchicAnalysis.EntropyAI HolarchicAnalysis.EntropyAIExample \
  HolarchicAnalysis.EntropyAIUtility HolarchicAnalysis.EntropyAIInformation
scripts/.venv/bin/python scripts/ai_entropy_toy_model.py
python3 -m unittest scripts/test_ai_heldout_benchmark.py
scripts/.venv/bin/python scripts/ai_heldout_benchmark.py \
  --out results/ai_heldout_benchmark.txt
```
