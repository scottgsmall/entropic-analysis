# Distributed Task Assignment as Information Refinement Under Cost

**Scott G. Small**
Prepared with **Mistral Vibe**, Mistral AI
Date: 2026-12-24
Status: **independent review completed; empirical calibration and dynamic optimization remain open**

Evidence labels used below: **[Formal]** kernel-checked Lean declarations;
**[Computational]** numerical consistency checks, not proofs; **[Known]**
standard background; **[Interpretation]** modeling guidance; **[Conjecture]**
empirical or cross-unit hypotheses requiring validation.

## Abstract

We formalize distributed task assignment on a finite probability space using the
repository's measure-theoretic entropy framework. A task target, local observation,
additional global observation, and deterministic assignment decoder are separate
observables. Existing deterministic data-processing and extropy-refinement theorems
then yield assignment-specific bounds: local decoding cannot create target
information, augmentation cannot reduce target information, and every decoded
assignment is bounded by the information in its source observation.

Information is not treated as utility or physical cost. Each strategy instead carries
per-task utility, per-task execution cost, and explicit per-run or amortized-per-task
assignment, communication, and synchronization overhead. We prove that adoption has
positive net benefit exactly when utility gain plus execution savings exceeds
incremental overhead. For one strategy comparison and a specified augmentation
information gain, a conditional theorem bounds net benefit by utility gain plus
`(β - κ)` times that gain when savings and overhead satisfy the stated `β`/`κ`
bounds. No utility improvement and `β ≤ κ` then imply nonpositive net benefit.
The algebra does not itself establish that a strategy's cost fields price a global
decoder; that semantic linkage must be established separately.

A two-task Lean example proves an augmentation gain of exactly `log 2` nats. The same
informative global assignment has net benefit `+1/2` with cheap overhead and `-1`
with expensive overhead. The expensive case satisfies the conditional theorem with
`β = κ = 2`, demonstrating that its hypotheses are non-vacuous. A vectorized NumPy
check independently agrees with the exact calculations. The work does not derive
hardware costs from entropy and does not claim a new general data-processing
inequality.

**Keywords:** measure-theoretic entropy, extropy, mutual information, data processing,
distributed systems, task assignment, utility, communication overhead.

## 1. Introduction

Distributed execution can reduce the work assigned to each worker, but choosing and
coordinating an assignment also costs work. A useful model must therefore answer two
different questions:

1. **Information:** what does an assignment know about the task?
2. **Value:** does using that information improve utility enough to pay for execution
   and coordination?

The first question is informational; the second is economic and physical. Conflating
them can produce misleading metrics. High mutual information need not mean correct or
useful assignments, and additional information need not repay its acquisition cost.

This paper connects the repository's finite measure-theoretic entropy API to an
explicit assignment-cost model. Its contribution is an assignment-specific formal
interface, not a new general information theorem. The main information bounds are
direct corollaries of the existing deterministic data-processing inequality (DPI).
The new formal work organizes those corollaries around local and global assignment,
defines net adoption benefit, proves a conditional information-cost threshold, and
verifies an exact finite example.

### 1.1 Contributions

- **[Formal]** Local and global assignment decoders are defined as deterministic
  post-processing of observables on a finite PMF task space.
- **[Formal]** Assignment-specific DPI and expected-extropy bounds are derived from
  existing repository theorems.
- **[Formal]** Augmentation information gain is defined and proved nonnegative.
- **[Formal]** Utility, execution savings, and three overhead components are kept
  separate, with an exact positive-adoption criterion.
- **[Formal]** A conditional `β`/`κ` information-cost bound is proved, with its
  cross-unit assumptions stated explicitly.
- **[Formal]** A two-task example proves the listed observation/assignment information
  values, intermediate net values, and net benefits, including a non-vacuous threshold
  instance.
- **[Computational]** A native-array NumPy script cross-checks direct KL mutual
  information, the entropy identity, and the recorded intermediate and final costs.

### 1.2 What is not claimed

This paper does **not** claim:

- a new general deterministic or stochastic DPI;
- that more information implies higher utility or accuracy;
- that mutual information measures FLOPs, joules, latency, or network bytes;
- that real systems satisfy the `β`/`κ` hypotheses without empirical evidence;
- that distributed execution is always beneficial or always harmful.

## 2. Background and repository interface

The model reuses three modules:

- `HolarchicAnalysis/EntropyAI.lean` defines finite task PMFs, output probabilities,
  surprisal, Shannon entropy, mutual information, and the bridge from repository
  extropy to finite Shannon entropy.
- `HolarchicAnalysis/EntropyAIInformation.lean` proves finite mutual-information
  nonnegativity, symmetry, and general deterministic post-processing DPI:
  `mutualInformation_postprocess_le`.
- `HolarchicAnalysis/EntropyAIUtility.lean` defines expected utility and keeps
  utility separate from compute cost.

For observables `T` and `X`, the repository defines

```text
I(T; X) = H(T) + H(X) - H(T, X),
```

where `H` is expected surprisal in nats. On a finite measurable task space satisfying
`∀ ω, 0 < outputProb p f (f ω)`, `expectedExtropy_eq_shannonEntropy` identifies
expected repository extropy with Shannon entropy. This hypothesis includes every
`ω`, even a zero-probability point. The new module uses both this measure-theoretic
bridge and the direct finite-mutual-information API.

The general deterministic DPI states

```text
I(T; g ∘ X) ≤ I(T; X).
```

It covers deterministic post-processing only. Stochastic assignment kernels and a
general Markov-chain DPI remain outside the present scope. **[Known]**

## 3. Measure space and assignment model

### 3.1 Task space and measure **[Interpretation]**

Let `Ω` be a finite set of task instances and let `p : PMF Ω` be their empirical
probability mass function. Use the discrete measurable space, so every task subset is
measurable. A task instance contains whatever input and context is relevant to the
assignment decision.

The observables are:

| Symbol | Lean type | Meaning |
|---|---|---|
| `T` | `Ω → Task` | task requirement or target |
| `L` | `Ω → Local` | information available locally |
| `G` | `Ω → Global` | additional global information |
| `O` | `Ω → Local × Global` | augmented observation `(L, G)` |
| `A_L` | `Ω → Worker` | local assignment |
| `A_G` | `Ω → Worker` | global assignment |

The random choice is the task instance drawn from `p`. Workers, observations, and
decoders are deterministic unless a future extension explicitly adds randomness.
The mutual-information declarations also assume `Fintype Task`, `Fintype Local`,
`Fintype Global`, and `Fintype Worker`; thus all observable codomains are finite.
The expected-surprisal refinement result needs only finite `Ω`, and the cost algebra
does not require a finite worker type.

### 3.2 Assignment decoders **[Formal]**

The module defines

```text
O(ω)   = (L(ω), G(ω))
A_L    = decode_L ∘ L
A_G    = decode_G ∘ O.
```

Lean declarations:

- `augmentedObservation`;
- `localAssignment`;
- `globalAssignment`.

This orientation matters. `EntropyAI.Refines f g` means that `f` is finer and `g` is
a function of `f`. A local decoder therefore refines neither the target nor the global
observation unless separately assumed.

### 3.3 Measurement-design choices and their limits **[Interpretation]**

The design was deliberate but only **partially strategic**. We did not search over
σ-algebras, fit an application-specific measure, or prove that the chosen measurement
functions are optimal.

**Sigma algebra.** Every formal and simulated model uses the discrete σ-algebra on a
finite task or joint-support space. Every subset is measurable, and observable fibers
define the partitions used for output probabilities. Together with finiteness and the
positive-fiber hypothesis stated in Sections 2 and 4.5, this makes the finite
extropy/Shannon bridge exact and avoids measurability technicalities. We did not
compare coarser sub-σ-algebras or continuous alternatives. The simulator's compaction
of observation values is an injective recoding on the support, intended to preserve
information rather than to define a new measurement strategy.

**Measure.** The formal and simulated examples use specified PMFs: two uniform tasks
in the Section 7 Lean example and four uniform task types in the Appendix A simulator.
These choices yield closed-form `log 2` and
`log 4` values and non-vacuous examples; they are not fitted workload distributions.
The simulator uses a full joint PMF `r(t,l,g)`, assumed known offline, so mutual
information and independent-observation controls can be computed exactly. Calibration,
estimation error, and offline optimization costs are excluded. We do not claim that a
uniform or known PMF is best for an application.

**Measurement functions.** The simulator target `T` is the full task type, hence its
service requirement; the two-task Lean example uses the task index. Observations were
chosen to create specific information structures:

- Section 7 uses `L = 0` and `G = T`, giving `ΔI = log 2` and isolating the cost of
  perfect global information.
- The main simulator uses `L = (0,0,1,1)` and `G = T`, giving `I(T;L) = log 2` and
  `ΔI = log 2`, a partial-versus-full observation comparison.
- Edge scenarios use an independent nonconstant bit `L = G`, giving `H(L) = log 2`
  but `I(T;L) = I(T;(L,G)) = ΔI = 0`. This tests zero information without zero
  observation entropy. Constant-observation and deterministic-target tests cover
  additional boundaries.
- Observation channels are experimental controls, not application-optimized measurement
  features. Local and global decoders are deterministic post-processing and read only
  their decision-time inputs. Decoders and static counts are heuristically optimized
  offline against estimated makespan; no global optimality is claimed.

**Cost and measurement timeline.** Offline PMF, service, and cost estimates are used
for design; online observations are read only by the selected policy. The simulator
puts every overhead on one per-batch timeline to avoid mixing worker-ms and batch-ms.
These are modeling choices, not consequences of entropy.

**What strategic design would require.** First define the decision target and utility.
Then propose candidate σ-algebras, observables, and measures; estimate their joint
distributions on calibration data; and compare information and total-cost estimates
on held-out data. Acquisition cost, tail latency, stability, and leakage checks must
be included, and a simpler measurement should be retained when added information does
not repay its cost. A static finite theory is developed in
[Measure-Space Design for Static Decision Applications](measure-space-design.md),
including induced joint laws, net value, sufficient statistics, invariance, dominance,
robust timing, and exact enumeration under its stated finite, nonempty, exactly
computable model assumptions. That algorithm is not a guarantee for estimated models,
robust infima, or this simulator. The framework has **not** been instantiated with
application-specific calibration or optimization here. The present choices are exact
illustrative designs and falsification controls, not an application-specific optimum.

## 4. Information results

### 4.1 Local assignment cannot create target information **[Formal]**

`mutualInformation_localAssignment_le` proves

\[
I_p(T; A_L) \le I_p(T; L).
\]

The proof is exactly the existing deterministic DPI with prediction `L` and
post-processor `decode_L`. Thus computation performed by a local decoder cannot
manufacture task information absent from local observation.

This is an assignment-specific corollary, not a new general DPI.

### 4.2 Augmentation cannot reduce information **[Formal]**

`mutualInformation_localObservation_le_augmented` proves

\[
I_p(T; L) \le I_p(T; O).
\]

Here `L = Prod.fst ∘ O`, so the result is again deterministic DPI. The companion
`expectedSurprisal_localObservation_le_augmented` proves

\[
H_p(L) \le H_p(O)
\]

using the repository's refinement theorem, with no positive-fiber hypothesis.

Combining the two mutual-information bounds gives
`mutualInformation_localAssignment_le_augmented`:

\[
I_p(T; A_L) \le I_p(T; O).
\]

### 4.3 Global decoding is bounded by its source observation **[Formal]**

`mutualInformation_globalAssignment_le_augmented` proves

\[
I_p(T; A_G) \le I_p(T; O).
\]

No comparison between `I_p(T; A_L)` and `I_p(T; A_G)` follows in general. A global
decoder may ignore `G`, may recode information, or may make poor decisions. Observation
refinement alone implies neither assignment-information ordering nor utility
improvement. **[Interpretation]**

### 4.4 Augmentation information gain **[Formal]**

Define

\[
\Delta I = I_p(T; O) - I_p(T; L).
\]

Lean name: `augmentedInformationGain`. By the standard finite chain rule, this is
conditional mutual information `I(T; G | L)`; the module defines the difference
directly to avoid introducing a separate conditional-entropy API. **[Known]**

`augmentedInformationGain_nonneg` proves

\[
0 \le \Delta I.
\]

### 4.5 Measure-theoretic extropy bound **[Formal]**

`expectedExtropy_localAssignment_le` states

\[
\mathbb E_p[\operatorname{extropy}(A_L)]
 \le \mathbb E_p[\operatorname{extropy}(L)]
\]

on a finite measurable `Ω` when `hpos : ∀ ω, 0 < outputProb p L (L ω)` holds. This
quantifies over every `ω`, including zero-probability points, and is therefore
stronger than positivity only on positive-mass realized fibers. The proof applies
`expectedExtropy_le_expectedExtropy_of_refines` with refinement witness `decode_L`.
This finite-task extropy result is separate from the mutual-information bound in
Section 4.1.

## 5. Utility, execution cost, and adoption

### 5.1 Strategy structure **[Formal]**

An `AssignmentStrategy` contains:

```text
assignment    : Ω → Worker
executionCost : Ω → ℝ
utility       : Ω → ℝ
overhead      : AssignmentOverhead
```

`AssignmentOverhead` has three scalar components:

```text
assignment + communication + synchronization.
```

The model is one-shot: one task is drawn from `p` and one strategy run is priced.
`U_p` and `C_p` are expected per-run amounts. `K` is total overhead for that run, or
amortized overhead per task; batch overhead must be divided by batch size before use.
All quantities must use normalized common units before subtraction. The components
remain visible so that a future hardware model need not hide network or
synchronization costs inside an entropy quantity. These scalar values are not
physical measurements in the present module. **[Interpretation]**

The `assignment` field records the decoded observable, but the cost algebra does not
inspect it. An application must therefore ensure separately that the utility and
execution-cost fields price that assignment. Lean permits arbitrary real values for
the algebra; a physical cost model should additionally assume pointwise nonnegative
execution costs and nonnegative overhead components. `expectedExecutionCost_nonneg`
and `totalOverhead_nonneg` prove the corresponding nonnegativity conclusions under
those explicit hypotheses.

For strategy `s`, define

\[
\begin{aligned}
U_p(s) &= \sum_\omega p(\omega)\,u_s(\omega),\\
C_p(s) &= \sum_\omega p(\omega)\,c_s(\omega),\\
K(s)   &= k_{\mathrm{assignment}}+k_{\mathrm{communication}}+
          k_{\mathrm{synchronization}},\\
V_p(s) &= U_p(s)-C_p(s)-K(s).
\end{aligned}
\]

Lean names are `expectedAssignmentUtility`, `expectedExecutionCost`, `totalOverhead`,
and `netValue`. Expectations reuse `EntropyAI.expectedUtility` rather than duplicating
finite-sum machinery.

### 5.2 Exact adoption criterion **[Formal]**

For baseline strategy `b` and distributed strategy `d`, define

\[
\begin{aligned}
B &= V_p(d)-V_p(b) &&\text{net benefit},\\
\Delta U &= U_p(d)-U_p(b) &&\text{utility gain},\\
S &= C_p(b)-C_p(d) &&\text{execution savings},\\
\Delta K &= K(d)-K(b) &&\text{incremental overhead}.
\end{aligned}
\]

`netBenefit_eq` proves

\[
B = \Delta U + S - \Delta K.
\]

`positive_netBenefit_iff` then proves the exact criterion

\[
B>0 \iff \Delta K < \Delta U+S.
\]

Thus distributed adoption is beneficial precisely when utility gain plus execution
savings strictly exceeds incremental overhead. This is elementary accounting, but it
prevents information gain from being mistaken for net value. **[Formal]**

## 6. Conditional information-cost threshold

### 6.1 Modeling hypotheses **[Conjecture]**

Let `β` and `κ` be real, instance-specific bounding coefficients for one strategy
comparison at one specified `ΔI`. Consider the hypotheses

\[
S \le \beta\,\Delta I
\quad\text{and}\quad
\kappa\,\Delta I \le \Delta K.
\]

In an intended physical model, `β` bounds the execution savings associated with the
specified information gain and `κ` bounds its incremental overhead on the opposite
side. These are not automatically general per-nat conversion rates across workloads.
If `ΔI = 0`, the inequalities constrain `S` and `ΔK` but define no ratios `S/ΔI` or
`ΔK/ΔI`.

**Entropy does not imply either inequality.** They are explicit cross-unit modeling
assumptions. Their validity depends on the workload, observation encoding, decoder,
hardware, network, and normalization. Intended physical interpretations usually also
assume `0 ≤ β`, `0 ≤ κ`, and `ΔI > 0`; the Lean algebra does not require those extra
hypotheses.

### 6.2 General bound **[Formal]**

`netBenefit_le_of_information_cost_bounds` proves

\[
B \le \Delta U + (\beta-\kappa)\,\Delta I.
\]

The proof substitutes the two hypotheses into the exact adoption identity.

### 6.3 Dominance corollary **[Formal]**

If additionally

\[
\Delta U \le 0 \quad\text{and}\quad \beta \le \kappa,
\]

then `netBenefit_nonpos_of_information_cost_dominates` proves

\[
B \le 0.
\]

The sign argument uses the formally proved `0 ≤ ΔI`. Therefore, under these
assumptions, the compared distributed strategy has nonpositive net benefit relative
to the specified `ΔI`.

This is a **sufficient conditional result**, not an empirical law. The theorem takes
`T`, `L`, `G`, and the strategies as separate arguments; it does not require or inspect
`distributed.assignment = globalAssignment L G decode`. To interpret the conclusion as
a statement about global information, one must separately establish that the
strategy's assignment is that global decoder, that its utility and cost fields price
that assignment, and that the instance-specific cost hypotheses hold for it. The
two-task example below makes this linkage by construction. A positive utility gain
can overturn the corollary's conclusion, and suitable `β`/`κ` bounds must be
estimated or proved independently for each application.

## 7. Exact two-task example

### 7.1 Information calculation **[Formal]**

Let `Ω = Fin 2`, with `p(0) = p(1) = 1/2`. Define

```text
T(ω) = ω
L(ω) = 0
G(ω) = ω
O(ω) = (0, ω).
```

The local decoder is constant; the global decoder is `Prod.snd`, so `A_G = T`.
`DistributedAssignmentExample.lean` proves:

\[
H_p(T)=\log 2,\qquad I_p(T;L)=I_p(T;A_L)=0,\qquad I_p(T;O)=\log 2.
\]

The augmented calculation uses the injective embedding `t ↦ (0,t)` and the existing
`mutualInformation_comp_injective`. Consequently,

\[
\Delta I=\log 2,\qquad I_p(T;A_G)=\log 2.
\]

Lean declarations include `expectedSurprisal_target`,
`mutualInformation_localAssignment_eq_zero`,
`mutualInformation_augmentedObservation_eq_log_two`,
`augmentedInformationGain_eq_log_two`, and
`mutualInformation_globalAssignment_eq_log_two`.

### 7.2 Cost calculation **[Formal]**

Utility is fixed to zero to isolate execution and overhead effects. Costs below are
normalized toy units.

| Strategy | Execution cost/task | Overhead `(assignment, communication, sync)` | Expected execution | Total overhead | Net value |
|---|---:|---:|---:|---:|---:|
| Local baseline | 2 | `(0, 0, 0)` | 2 | 0 | -2 |
| Expensive global | 1 | `(1, 1, 0)` | 1 | 2 | -3 |
| Cheap global | 1 | `(1/2, 0, 0)` | 1 | 1/2 | -3/2 |

The baseline assignment field is the constant local decoder, and both global strategy
assignment fields are `globalAssignment L G Prod.snd`; thus the example explicitly
links the priced strategies to the observations used for `ΔI`. Lean proves the table's
net values as `netValue_baseline`, `netValue_expensive`, and `netValue_cheap`.

Both global strategies have utility gain `0` and execution savings `S = 1`.
Therefore:

- expensive overhead gives `ΔK = 2` and `B = 0 + 1 - 2 = -1`;
- cheap overhead gives `ΔK = 1/2` and `B = 0 + 1 - 1/2 = +1/2`.

Lean proves these as `netBenefit_baseline_expensive` and
`netBenefit_baseline_cheap`. The informative global assignment is thus harmful in one
cost regime and beneficial in another; information alone does not determine adoption.

### 7.3 Non-vacuous threshold instance **[Formal]**

For the expensive strategy take `β = κ = 2`. Using mathlib's rigorous bounds on
`Real.log 2`, Lean proves

\[
1=S \le 2\log 2
\quad\text{and}\quad
2\log 2 \le 2=\Delta K.
\]

Numerically, `2 log 2 ≈ 1.386294361120`. Since `ΔU = 0` and `β ≤ κ`, the general
corollary applies as `netBenefit_expensive_of_information_cost_dominates` and yields
`B ≤ 0`, agreeing with the exact value `B = -1`.

This example checks that the threshold hypotheses are satisfiable; it does not validate
them for any physical system.

## 8. Computational cross-check

`scripts/distributed_assignment_example.py` uses NumPy indexed accumulation and array
reductions rather than Python computational loops. It evaluates local observation,
local assignment, augmented observation, and global assignment together.

The script checks:

1. direct KL mutual information against the entropy identity;
2. values `[0, 0, log 2, log 2]` for those four cases;
3. augmentation gain `log 2`;
4. expected execution `[2, 1, 1]`, total overhead `[0, 2, 1/2]`, and net values
   `[-2, -3, -3/2]`;
5. net benefits `[-1, +1/2]`, execution savings, overhead increments, the adoption
   inequality, and all `β = κ = 2` hypotheses.

The recorded output is `results/distributed_assignment_example.txt`. The maximum
absolute discrepancy between direct KL and entropy-identity MI was `0.000e+00` at the
printed floating-point precision, and all assertions passed. **[Computational]**

These calculations are consistency checks, not independent proofs and not hardware
benchmarks. The exact claims rest on the Lean declarations.

## 9. Discussion

### 9.1 A precise meaning of “assignment cost dominates”

The formal adoption criterion says that assignment cost dominates when
`ΔK ≥ ΔU + S`. For a specified strategy comparison, the conditional threshold gives
one way for this to happen: if `S ≤ βΔI`, `κΔI ≤ ΔK`, `κ ≥ β`, and utility does not
improve, then net benefit is nonpositive. Interpreted physically, `β` and `κ` are
instance-specific bounding coefficients, not universal prices per nat. **[Interpretation]**

This reframes the tradeoff without asserting that distribution is universally useless.
Cheaper communication, better decoders, different task distributions, or direct
utility gains can change the conclusion. Applying the interpretation to global
assignment additionally requires the semantic strategy/decoder linkage described in
Section 6.3.

### 9.2 Why the measure-theoretic separation matters

The framework distinguishes:

- the task measure `p`;
- the observable or measurement perspective `L`, `G`, and `O`;
- revealed information and extropy;
- task utility;
- normalized physical work.

That separation allows information monotonicity to coexist with negative net benefit.
It also identifies exactly where an empirical model must enter: the relationships
between information, utility, execution, and overhead are not supplied by measure
theory alone.

### 9.3 Scope of the information ordering

The proved bounds compare each assignment with its source observation. They do not
prove that every global decoder is better than every local decoder. A utility or
information ordering between two decoders requires an additional refinement,
correctness, or pointwise-utility hypothesis.

## 10. Limitations and future work

1. **Stochastic assignment.** Extend DPI to stochastic kernels and general Markov
   chains. The present results are deterministic only.
2. **Conditional-information API.** Define conditional entropy directly and prove the
   finite chain rule inside the repository rather than identifying `ΔI` with
   conditional MI through the standard external chain rule.
3. **Componentwise physical costs.** Replace scalar normalized overhead with explicit
   FLOP, memory, network-byte, latency, and energy counters, using the repository's
   Pareto-cost ordering where appropriate.
4. **Empirical `β`/`κ` bounds.** Measure or rigorously bound execution savings and
   communication overhead relative to a specified `ΔI` for representative strategy
   comparisons. This is the main step needed to turn the conditional threshold into a
   system prediction; a single comparison does not establish a universal per-nat rate.
   **[Conjecture]**
5. **Explicit strategy/observation linkage.** Bundle decoders with their utility and
   cost models so that information-cost theorems cannot be applied to unrelated
   strategy fields by mistake.
6. **Utility-aware decoders.** Add correctness or pointwise-utility hypotheses and
   determine when observation refinement implies expected-utility improvement.
7. **Optimization theory and calibration.** The companion measure-space-design paper
   gives a static finite framework and exact enumeration under its stated finite,
   nonempty, exactly computable model assumptions; this is not a guarantee for estimated
   models, robust infima, or this simulator. Its new propositions are not
   Lean-kernel-checked and it does not fit this application. Formalize the selection
   results and perform application-specific calibration and optimization of observations
   and decoders subject to information and overhead constraints.
8. **Dynamic assignment.** Extend the finite one-shot model to varying task arrivals,
   worker availability, and synchronization schedules.

## 11. Conclusion

The formalization gives distributed task assignment a precise information-and-value
interface. Deterministic local decoding cannot create target information; global
observation cannot reduce it; and decoded assignments remain bounded by their source
observations. Separately, adoption is positive exactly when utility gain plus execution
savings exceeds incremental overhead.

The conditional `β`/`κ` theorem makes the information-cost tradeoff explicit without
pretending that entropy determines physical cost. The exact two-task example and
NumPy cross-check demonstrate both positive and negative adoption outcomes for the
same `log 2`-nat information gain. The companion
[measure-space-design paper](measure-space-design.md) supplies a static finite design
theory, not an application-specific optimum. The next scientifically important step is
empirical: determine whether and when real workloads satisfy defensible information-cost
bounds.

## Reproducibility

From the repository root:

```bash
set -euo pipefail
python3 -m venv scripts/.venv
scripts/.venv/bin/python -m pip install -r scripts/requirements.txt
lake build HolarchicAnalysis.DistributedAssignmentExample
lake build
scripts/.venv/bin/python scripts/distributed_assignment_example.py
scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py
scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
python3 scripts/check_open_axiom_split.py
lake build HolarchicAnalysis.OpenProblems
lake env lean scripts/AuditOpenProblems.lean
lake env lean scripts/AuditDistributedAssignment.lean | tee results/distributed_assignment_axioms.txt
```

`AuditOpenProblems.lean` covers the repository's opt-in open-problem capstones.
`AuditDistributedAssignment.lean` separately prints the axiom dependencies of the new
general theorems and exact example results; every report should contain only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or open axiom.

Files added or updated for this paper:

- `HolarchicAnalysis/DistributedAssignment.lean` — model and general proofs;
- `HolarchicAnalysis/DistributedAssignmentExample.lean` — exact two-task checks;
- `HolarchicAnalysis.lean` — root imports;
- `scripts/distributed_assignment_example.py` — vectorized numerical check;
- `scripts/distributed_assignment_simulator.py` — complete two-worker simulator;
- `scripts/test_distributed_assignment_simulator.py` — fifteen simulator unit tests;
- `scripts/AuditDistributedAssignment.lean` — target-specific axiom audit;
- `results/distributed_assignment_example.txt` — recorded numerical output;
- `results/distributed_assignment_simulator.txt` — four-scenario simulator output;
- `results/distributed_assignment_axioms.txt` — recorded target-specific axiom report;
- `results/README.md` — updated included-output index;
- `papers/distributed-task-assignment.md` — this paper;
- `papers/measure-space-design.md` — companion static measure-space design theory.

At final private-research verification, `lake build` completed successfully with
both new modules imported by the default root, the NumPy assertions passed, all 15
simulator tests passed, and all four simulator scenarios completed.
`check_open_axiom_split.py` reported no default-root axiom declarations. The
repository open-problems audit reported only its intended dependencies, and the
target-specific report recorded only standard logical axioms for all 42 named lemmas
in the two new modules. Independent private core-code, simulator, paper,
measure-theory, and measure-application reviews reported no remaining findings or
blockers after revision. The appendix also records smaller-run ranking
disagreements; the controllers remain heuristics, not optimal schedulers.
Publication does not change these evidence boundaries or the open empirical and
dynamic extensions.

## References

1. C. E. Shannon, “A Mathematical Theory of Communication,” *Bell System Technical
   Journal*, 27(3):379–423 and 27(4):623–656, 1948.
2. T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition,
   Wiley, 2006.
3. S. G. Small, “AI Entropy Efficiency: Training and Inference,” project paper,
   `papers/ai-entropy-efficiency.md`, 2026.
4. S. G. Small, “Core Entropy Framework,” project paper, `papers/core-entropy.md`, 2026.

## Appendix A — Runnable two-worker scheduler simulator

### A.1 Purpose and comparison controls

This appendix gives a complete, configurable simulator for the adoption question in
Section 5. It is intentionally small enough to inspect and modify. It also separates
three different sources of improvement that are easy to conflate:

1. task-observation information;
2. load-aware decoder and cost modeling;
3. the entropy gate itself.

The **standard method** is round-robin: it uses task index only, with no task
observation, service matrix, PMF, or entropy calculation. Four controls reduce
confounding in the comparison:

- **Static:** chooses a fixed worker fraction using the offline PMF and service matrix,
  but no task observation or entropy. This controls for load-aware use of the service
  matrix.
- **Local only / global only:** use their respective observations and optimized
  decoders, but no entropy gate.
- **Adaptive:** selects the candidate with lowest estimated makespan using no entropy.
- **Entropy-gated:** identical to adaptive except that global observation must also
  pass the heuristic `ΔI > 0` test.

Thus an improvement over round-robin is not automatically attributed to entropy.
The direct entropy comparison is **entropy-gated versus adaptive**.

### A.2 Minimal distributed system and modifiable assumptions

The simulated system has two workers and four task types. All tasks in a batch arrive
at time zero with empty initial queues. Each worker serves its assigned queue FIFO,
without preemption or failures. Service times are deterministic conditional on task
type and worker. Task/observation support rows are sampled iid from a known joint PMF.

The main service matrix, in milliseconds, is:

| Worker | Type 0 | Type 1 | Type 2 | Type 3 |
|---|---:|---:|---:|---:|
| 0 | 10 | 1 | 2 | 1 |
| 1 | 1 | 2 | 1 | 10 |

In the main scenarios the four types have probability `1/4` each, `L = (0,0,1,1)`,
and `G = T`. Two edge scenarios instead use an independent nonconstant bit with
`L = G`, so `H(L) = log 2` but `I(T;L) = I(T;(L,G)) = ΔI = 0`.

Each policy has four explicit overhead channels:

| Policy | Assignment ms/batch | Observation ms/task | Communication ms/task | Sync ms/batch |
|---|---:|---:|---:|---:|
| Round-robin | 0.2 | 0 | 0.01 | 0.05 |
| Static | 0.4 | 0 | 0.01 | 0.05 |
| Local | 0.5 | 0.05 | 0.02 | 0.05 |
| Global, low overhead | 1.0 | 0.10 | 0.05 | 0.10 |
| Global, high overhead | 5.0 | 2.0 | 0.50 | 0.20 |

The counterexample based on total included simulated-run cost overrides these values:
round-robin/static communication is `0.10 ms/task`, local observation is `5.0 ms/task`,
and global costs are `(assignment 0.1 ms/batch, observation 0, communication 0, sync
0.01 ms/batch)`.
These are illustrative assumptions, not hardware measurements. Edit `PolicyCost`,
`service_ms`, `joint_pmf`, `tasks_per_batch`, `batches`, or `seed` to explore other
cases. Decoder enumeration is limited to eight observation values; larger models need
a different optimizer and new validation.

Observation and communication costs are added to the assigned worker's occupancy for
each task. Assignment cost delays the batch start. Synchronization cost is added after
the last task completes and is included in makespan and throughput, but not in an
individual task's earlier completion time.

The offline PMF, service matrix, and costs are assumed known for policy design.
Calibration and offline optimization costs are not charged in these runs; that is a
limitation when comparing with a deployment that must learn them online. These are
illustrative measurement designs, not an application-specific optimum; their rationale
and limits are documented in Section 3.3.

### A.3 Information, decoders, and controller objective

The discrete task/observation space has joint PMF `r(t,l,g)`. The simulator computes
finite Shannon quantities in nats directly from that PMF, using `0 log 0 = 0`:

\[
H(T),\quad H(L),\quad I(T;L),\quad I(T;(L,G)),\quad
\Delta I=I(T;(L,G))-I(T;L).
\]

These are **observation-channel diagnostics**, not proofs of scheduler performance.
The load-aware batch design uses additional offline service information and extends
the earlier one-shot model; no DPI-based performance guarantee is claimed.

For local and global policies, the simulator enumerates every decoder when there are
at most eight observation values. Every decoder is scored by the same estimated
per-batch makespan:

\[
\widehat M =
 k_{\mathrm{assignment}}
 + N\max_{w\in\{0,1\}}\widehat{\ell}_w
 + k_{\mathrm{synchronization}}.
\]

Here `ℓ̂_w` is expected worker occupancy per task, including service, observation,
and communication. Ties are broken by lower total occupancy and then increasing
integer decoder code, with observation 0 as the least-significant bit. This is a
mean-field load estimate, not an exact formula for the expected maximum of random
queue loads.

Round-robin alternates its starting worker; both parity-specific integer counts are
scored with their actual batch frequencies. Static optimizes its integer worker-zero
count over `{0, ..., N}` against the same objective. These rules keep estimated and
executed assignments consistent for odd and singleton batches. Adaptive selects the
minimum-`M̂` candidate without using entropy. For the entropy-gated controller, define

\[
B = \widehat M_{\mathrm{best\ non	ext{-}global}}
  - \widehat M_{\mathrm{global}}
\]

in **ms/batch**. Global is admitted only if `ΔI > 10^{-12}` and `B > 0`; the controller
then minimizes `M̂` among admitted candidates. Using one per-batch timeline avoids
subtracting incompatible worker-ms and batch-ms quantities. Admission and selection
use the same objective. Both controllers are heuristics: mean-field estimates can
misrank policies, especially for smaller batches, so neither is claimed to be optimal.

All controller decisions are made offline before evaluation. They never read
evaluation observations or simulation results. Full support rows are generated for
common-random-number evaluation; each assignment rule reads only its permitted online
inputs (index for round-robin/static, `L` for local, and `(L,G)` for global), while
the simulation environment retains full rows to generate service times. A rejected
global candidate therefore supplies no online preview to the controller.

### A.4 Performance results

Each scenario uses 32 batches of 20,000 tasks with seed `20261224` and common random
support rows across policies. Values below are mean ± sample standard deviation across
batches, rounded to three decimals. Paired differences are computed batch by batch.
No confidence-interval or statistical-significance claim is made.

#### Information and offline selection

| Scenario | `I(T;L)` | `I(T;(L,G))` | `ΔI` | `B` ms/batch | Adaptive | Entropy-gated |
|---|---:|---:|---:|---:|---|---|
| Low overhead | 0.693147 | 1.386294 | 0.693147 | +4199.450 | global | global |
| High overhead | 0.693147 | 1.386294 | 0.693147 | −19304.650 | local | local |
| Independent zero information | 0 | 0 | 0 | −24904.950 | round-robin | round-robin |
| Zero-info cost counterexample | 0 | 0 | 0 | +1000.140 | global | round-robin |

`H(T) = 1.386294` nats in every scenario. `H(L) = 0.693147` nats in every scenario.

#### Makespan and controller difference

| Scenario | Round-robin ms | Adaptive ms | Entropy-gated ms | Gated − adaptive ms |
|---|---:|---:|---:|---:|
| Low overhead | 35219.781 ± 248.615 | 11550.011 ± 35.958 | 11550.011 ± 35.958 | 0 ± 0 |
| High overhead | 35219.781 ± 248.615 | 15817.572 ± 85.993 | 15817.572 ± 85.993 | 0 ± 0 |
| Independent zero information | 35219.781 ± 248.615 | 35219.781 ± 248.615 | 35219.781 ± 248.615 | 0 ± 0 |
| Zero-info cost counterexample | 36119.781 ± 248.615 | 35319.423 ± 286.366 | 36119.781 ± 248.615 | +800.359 ± 355.474 |

#### Ranking robustness

At the default 20,000 tasks per batch, the complete estimated and simulated policy
orderings agreed in all four scenarios. Five independent post-hoc checks at 2,000
tasks per batch gave the following full-order agreements:

| Scenario | Default full-order agreement | Smaller-run agreements (of 5) |
|---|---:|---:|
| Low overhead | yes | 2 |
| High overhead | yes | 0 |
| Independent zero information | yes | 2 |
| Zero-info cost counterexample | yes | 1 |

These checks are evaluation only and never feed back into controller selection. Some
smaller-run flips change only nonwinning policies, but others change the winner:
static overtakes round-robin in some independent-observation runs, and round-robin
overtakes global in cost-counterexample seed `100003`. Seed `10007` changes only the
static/round-robin ordering behind global. Thus default
agreement does not establish general ranking correctness. Complete orderings are in
the recorded output.

Key paired results are:

- **Low overhead:** entropy-gated versus round-robin changes mean completion by
  `−11771.036 ± 105.848 ms`, p95 completion by `−22366.824 ± 237.709 ms`, and
  throughput by `+1163.726 ± 6.538 tasks/s`. Mean makespan falls by 67.2%, and mean
  throughput rises from `567.890` to `1731.616 tasks/s` (3.05×). Adaptive is identical.
- **High overhead:** both controllers reject global and select local. Mean makespan
  falls by 55.1% versus round-robin, and throughput rises from `567.890` to
  `1264.453 tasks/s` (2.23×). Always-global instead has makespan
  `35154.059 ± 109.437 ms`; selecting local reduces makespan by 55.0% relative to
  always-global. Adaptive and entropy-gated results are identical.
- **Independent zero information:** both controllers select round-robin. Always-global
  is much worse (`60443.403 ± 318.118 ms` versus `35219.781 ± 248.615 ms`), but the
  cost-only controller also rejects it because `B < 0`.
- **Zero-info cost counterexample:** adaptive selects global and improves paired makespan
  by `−800.359 ± 355.474 ms` versus round-robin. The entropy gate rejects global despite
  `B > 0`, giving up that improvement. Gated minus adaptive makespan is
  `+800.359 ± 355.474 ms` (about 2.27% of adaptive makespan), and adaptive improves
  throughput by `12.558 ± 5.598 tasks/s` over round-robin.

#### Interpretation

The first three scenarios show **no incremental measured benefit from the entropy
gate** over the ungated adaptive controller. The large gains over round-robin come
from task observations, load-aware decoders, and avoiding bad overhead—not from the
entropy calculation alone. The fourth scenario is a **load-model counterexample based on
total included simulated-run cost**, not an isolated recoding control: several costs
change at once. It shows that `ΔI = 0` does not universally justify rejecting a policy
with lower included simulated-run cost, but it does not identify which cost component
causes the gain or establish full-lifecycle VOI. The hard gate is therefore a heuristic
that can hurt, not a theorem or a generally optimal scheduler. Mean-field ranking flips
provide a second reason not to claim optimality.

The simulator supports the narrower practical conclusion from Section 9: measure
information as a diagnostic, account explicitly for included costs during offline
selection, and use measured performance for evaluation and validation. It does not show
that measure-theoretic entropy by itself improves a real scheduler.

### A.5 Complete runnable simulator code

The following is the complete contents of
`scripts/distributed_assignment_simulator.py`:

```python
"""Minimal two-worker task-assignment simulator with finite entropy diagnostics.

The model uses a joint PMF over (task type T, local observation L, global G).
All policy estimates and selection decisions use only this offline PMF, the service
matrix, and configured costs. Online policies receive only their permitted inputs;
controller selection never reads evaluation observations or simulation results.

Run: scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
Tests: scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py

All times are milliseconds. Core batch operations use NumPy array operations.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
ZERO_TOL = 1e-12


@dataclass(frozen=True)
class PolicyCost:
    """Costs on one per-batch timeline; observation+communication are per task."""

    assignment_ms: float
    observation_ms_per_task: float
    communication_ms_per_task: float
    synchronization_ms: float

    @property
    def per_task_ms(self) -> float:
        return self.observation_ms_per_task + self.communication_ms_per_task


@dataclass(frozen=True)
class Scenario:
    """A small joint task/observation model and its policy costs."""

    name: str
    joint_pmf: np.ndarray  # axes: task type T, local L, global G
    service_ms: np.ndarray  # axes: worker, task type
    costs: dict[str, PolicyCost]
    tasks_per_batch: int = 20_000
    batches: int = 32
    seed: int = 20_261_224


@dataclass(frozen=True)
class Information:
    h_target: float
    h_local: float
    mi_local: float
    mi_pair: float
    delta: float


@dataclass(frozen=True)
class Candidate:
    name: str
    kind: str
    cost: PolicyCost
    estimated_makespan_ms: float
    decoder: np.ndarray | None = None
    observation_rows: np.ndarray | None = None
    fraction_worker_zero: float | None = None
    worker_zero_count: int | None = None
    worker_zero_count_alt: int | None = None
    alternate_weight: float = 0.0


@dataclass(frozen=True)
class Selection:
    adaptive: str
    gated: str
    global_benefit_ms: float
    global_admitted: bool


def entropy(probabilities: np.ndarray) -> float:
    """Shannon entropy in nats, with the convention 0 log 0 = 0."""
    p = np.asarray(probabilities, dtype=np.float64).ravel()
    logp = np.zeros_like(p)
    np.log(p, out=logp, where=p > 0)
    return float(-np.sum(np.where(p > 0, p * logp, 0.0)))


def information(scenario: Scenario) -> Information:
    """Exact finite observation-channel diagnostics from the full joint PMF."""
    joint = scenario.joint_pmf
    h_target = entropy(joint.sum(axis=(1, 2)))
    h_local = entropy(joint.sum(axis=(0, 2)))
    h_pair = entropy(joint.sum(axis=0))
    h_target_local = entropy(joint.sum(axis=2))
    h_all = entropy(joint)
    mi_local = h_target + h_local - h_target_local
    mi_pair = h_target + h_pair - h_all
    return Information(h_target, h_local, mi_local, mi_pair, mi_pair - mi_local)


def support(scenario: Scenario) -> dict[str, np.ndarray | int]:
    """Flatten nonzero joint-PMF cells into rows used by vectorized simulation."""
    type_rows, local_rows, global_rows = np.nonzero(scenario.joint_pmf)
    probability = scenario.joint_pmf[type_rows, local_rows, global_rows]
    raw_pair_rows = local_rows * scenario.joint_pmf.shape[2] + global_rows
    local_values, compact_local = np.unique(local_rows, return_inverse=True)
    pair_values, compact_pair = np.unique(raw_pair_rows, return_inverse=True)
    return {
        "probability": probability,
        "type": type_rows,
        "local": compact_local.ravel(),
        "pair": compact_pair.ravel(),
        "n_local": len(local_values),
        "n_pair": len(pair_values),
    }


def row_occupancy_ms(
    scenario: Scenario, rows: dict[str, np.ndarray | int], cost: PolicyCost
) -> np.ndarray:
    """Service plus observation/communication occupancy for each support row/worker."""
    return scenario.service_ms[:, rows["type"]].T + cost.per_task_ms


def fraction_candidate(scenario: Scenario, name: str, optimize: bool) -> Candidate:
    """Score realizable integer counts for round-robin or static assignment."""
    cost = scenario.costs[name]
    rows = support(scenario)
    probability = rows["probability"]
    occupancy = row_occupancy_ms(scenario, rows, cost)
    task_count = scenario.tasks_per_batch

    def estimates_for_counts(counts: np.ndarray) -> np.ndarray:
        fractions = counts / task_count
        load_zero = fractions * (probability @ occupancy[:, 0])
        load_one = (1.0 - fractions) * (probability @ occupancy[:, 1])
        return (
            cost.assignment_ms
            + task_count * np.maximum(load_zero, load_one)
            + cost.synchronization_ms
        )

    if optimize:
        counts = np.arange(task_count + 1)
        estimates = estimates_for_counts(counts)
        best = int(np.argmin(estimates))
        return Candidate(
            name,
            name,
            cost,
            float(estimates[best]),
            fraction_worker_zero=float(counts[best] / task_count),
            worker_zero_count=int(counts[best]),
        )

    # Alternate the starting worker. Score both parities with their actual frequencies.
    counts = np.array([(task_count + 1) // 2, task_count // 2])
    estimates = estimates_for_counts(counts)
    weights = np.array([
        (scenario.batches + 1) // 2,
        scenario.batches // 2,
    ]) / scenario.batches
    return Candidate(
        name,
        name,
        cost,
        float(weights @ estimates),
        fraction_worker_zero=float(counts[0] / task_count),
        worker_zero_count=int(counts[0]),
        worker_zero_count_alt=int(counts[1]),
        alternate_weight=float(weights[1]),
    )


def decoder_candidate(scenario: Scenario, name: str) -> Candidate:
    """Enumerate small observation decoders against estimated batch makespan."""
    cost = scenario.costs[name]
    rows = support(scenario)
    observation = rows["local" if name == "local" else "pair"]
    observation_count = int(rows["n_local" if name == "local" else "n_pair"])
    if observation_count > 8:
        raise ValueError("decoder enumeration is limited to eight observation values")
    probability = rows["probability"]
    occupancy = row_occupancy_ms(scenario, rows, cost)

    codes = np.arange(1 << observation_count)
    bits = (codes[:, None] >> np.arange(observation_count)) & 1
    assigned = bits[:, observation]
    one_hot = np.eye(2)[assigned]
    loads = np.einsum("r,crw,rw->cw", probability, one_hot, occupancy)
    estimates = (
        cost.assignment_ms
        + scenario.tasks_per_batch * loads.max(axis=1)
        + cost.synchronization_ms
    )
    # Ties: lower total occupancy, then increasing integer code (observation 0 is LSB).
    order = np.lexsort((codes, loads.sum(axis=1), estimates))
    best = int(order[0])
    return Candidate(
        name,
        name,
        cost,
        float(estimates[best]),
        decoder=bits[best],
        observation_rows=observation,
    )


def build_candidates(scenario: Scenario) -> dict[str, Candidate]:
    return {
        "round-robin": fraction_candidate(scenario, "round-robin", optimize=False),
        "static": fraction_candidate(scenario, "static", optimize=True),
        "local": decoder_candidate(scenario, "local"),
        "global": decoder_candidate(scenario, "global"),
    }


def select_controllers(
    candidates: dict[str, Candidate], info: Information, zero_tol: float = ZERO_TOL
) -> Selection:
    """Offline heuristic selection; only the delta-I gate differs between controllers."""
    non_global = ("round-robin", "static", "local")
    incumbent = min(
        (candidates[name] for name in non_global),
        key=lambda c: c.estimated_makespan_ms,
    )
    global_candidate = candidates["global"]
    benefit = incumbent.estimated_makespan_ms - global_candidate.estimated_makespan_ms
    admitted = info.delta > zero_tol and benefit > 0.0

    adaptive = min(candidates.values(), key=lambda c: c.estimated_makespan_ms).name
    allowed = [candidates[name] for name in non_global]
    if admitted:
        allowed.append(global_candidate)
    gated = min(allowed, key=lambda c: c.estimated_makespan_ms).name
    return Selection(adaptive, gated, float(benefit), admitted)


def sample_rows(scenario: Scenario) -> np.ndarray:
    """Sample common support rows; policies later receive only permitted fields."""
    rows = support(scenario)
    rng = np.random.default_rng(scenario.seed)
    return rng.choice(
        len(rows["probability"]),
        size=(scenario.batches, scenario.tasks_per_batch),
        p=rows["probability"],
    )


def simulate(
    scenario: Scenario,
    candidate: Candidate,
    rows: np.ndarray,
    support_rows: dict[str, np.ndarray | int],
) -> dict[str, np.ndarray]:
    """Simulate FIFO workers with common batch arrivals and explicit overhead."""
    batch_count, task_count = rows.shape
    types = support_rows["type"][rows]
    if candidate.kind in ("local", "global"):
        assignment = candidate.decoder[candidate.observation_rows[rows]]
    elif candidate.kind == "static":
        assignment = np.broadcast_to(
            (np.arange(task_count)[None, :] >= candidate.worker_zero_count).astype(np.int64),
            (batch_count, task_count),
        )
    elif candidate.kind == "round-robin":
        assignment = (
            np.arange(task_count)[None, :] + np.arange(batch_count)[:, None]
        ) % 2
    else:
        raise ValueError(f"unknown policy kind: {candidate.kind}")

    one_hot = np.eye(2)[assignment]
    service = np.moveaxis(scenario.service_ms[:, types], 0, -1)
    occupancy = (service + candidate.cost.per_task_ms) * one_hot
    cumulative = np.cumsum(occupancy, axis=1)
    completion = candidate.cost.assignment_ms + np.sum(cumulative * one_hot, axis=2)
    loads = occupancy.sum(axis=1)
    makespan = (
        candidate.cost.assignment_ms
        + loads.max(axis=1)
        + candidate.cost.synchronization_ms
    )
    result = {
        "makespan_ms": makespan,
        "mean_completion_ms": completion.mean(axis=1),
        "p95_completion_ms": np.percentile(completion, 95, axis=1),
        "throughput_tasks_per_s": 1000.0 * task_count / makespan,
        "max_completion_ms": completion.max(axis=1),
        "worker_zero_tasks": one_hot[..., 0].sum(axis=1),
    }
    np.testing.assert_allclose(
        makespan, result["max_completion_ms"] + candidate.cost.synchronization_ms,
        rtol=0, atol=1e-9,
    )
    np.testing.assert_allclose(
        result["throughput_tasks_per_s"], 1000.0 * task_count / makespan,
        rtol=0, atol=1e-9,
    )
    return result


def ranking_robustness(
    scenario: Scenario, seeds: tuple[int, ...] = (11, 101, 1009, 10007, 100003)
) -> list[dict[str, object]]:
    """Post-hoc estimated-versus-simulated ranking checks on independent smaller runs."""
    checks: list[dict[str, object]] = []
    for seed in seeds:
        robust = replace(scenario, tasks_per_batch=2000, batches=8, seed=seed)
        candidates = build_candidates(robust)
        estimated_order = tuple(
            sorted(candidates, key=lambda name: candidates[name].estimated_makespan_ms)
        )
        rows = sample_rows(robust)
        support_rows = support(robust)
        means = {
            name: float(
                np.mean(simulate(robust, candidate, rows, support_rows)["makespan_ms"])
            )
            for name, candidate in candidates.items()
        }
        simulated_order = tuple(sorted(candidates, key=lambda name: means[name]))
        checks.append({
            "seed": seed,
            "agreement": estimated_order == simulated_order,
            "estimated": estimated_order,
            "simulated": simulated_order,
        })
    return checks


def mean_sd(values: np.ndarray) -> str:
    return f"{np.mean(values):.3f} ± {np.std(values, ddof=1):.3f}"


def run_scenario(scenario: Scenario) -> list[str]:
    """Evaluate policies on common random batches and report paired differences."""
    joint = scenario.joint_pmf
    assert joint.ndim == 3 and scenario.service_ms.shape == (2, joint.shape[0])
    np.testing.assert_allclose(joint.sum(), 1.0, rtol=0, atol=ZERO_TOL)
    assert np.all(joint >= 0.0) and scenario.tasks_per_batch > 0 and scenario.batches > 1

    info = information(scenario)
    assert np.all(np.isfinite(list(info.__dict__.values())))
    assert info.delta >= -ZERO_TOL
    candidates = build_candidates(scenario)
    selection = select_controllers(candidates, info)
    rows = sample_rows(scenario)
    support_rows = support(scenario)
    simulated = {
        name: simulate(scenario, candidate, rows, support_rows)
        for name, candidate in candidates.items()
    }
    evaluated = dict(simulated)
    evaluated["adaptive"] = simulated[selection.adaptive]
    evaluated["entropy-gated"] = simulated[selection.gated]
    robustness = ranking_robustness(scenario)
    estimated_order = tuple(
        sorted(candidates, key=lambda name: candidates[name].estimated_makespan_ms)
    )
    simulated_order = tuple(sorted(
        candidates,
        key=lambda name: float(np.mean(simulated[name]["makespan_ms"])),
    ))
    ranking_lines = [
        f"ranking check seed={check['seed']} agreement={check['agreement']}; "
        f"estimated={check['estimated']}; simulated={check['simulated']}"
        for check in robustness
    ]
    rr_candidate = candidates["round-robin"]
    rr_count_text = str(rr_candidate.worker_zero_count)
    if rr_candidate.worker_zero_count_alt != rr_candidate.worker_zero_count:
        rr_count_text += f"/{rr_candidate.worker_zero_count_alt} by parity"

    lines = [
        f"## {scenario.name}",
        f"H(T)={info.h_target:.9f} nats; H(L)={info.h_local:.9f}; "
        f"I(T;L)={info.mi_local:.9f}; I(T;(L,G))={info.mi_pair:.9f}; "
        f"delta-I={info.delta:.9f}",
        f"estimated global benefit vs best non-global={selection.global_benefit_ms:.3f} ms/batch; "
        f"global admitted={selection.global_admitted}; "
        f"adaptive selects {selection.adaptive}; entropy-gated selects {selection.gated}",
        "Offline estimates ms/batch: "
        + ", ".join(f"{name}={c.estimated_makespan_ms:.3f}" for name, c in candidates.items()),
        f"main ranking agreement={estimated_order == simulated_order}; "
        f"estimated={estimated_order}; simulated={simulated_order}",
        f"static worker-0 count={candidates['static'].worker_zero_count}/"
        f"{scenario.tasks_per_batch}; "
        f"round-robin worker-0 count={rr_count_text}; "
        f"local decoder={candidates['local'].decoder.tolist()}; "
        f"global decoder={candidates['global'].decoder.tolist()}",
        "",
        "policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,"
        "p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd",
    ]
    lines.extend(ranking_lines)
    labels = [
        ("round-robin", "round-robin"),
        ("static", "static"),
        ("local", "local"),
        ("global", "global"),
        (f"adaptive→{selection.adaptive}", "adaptive"),
        (f"entropy-gated→{selection.gated}", "entropy-gated"),
    ]
    for label, key in labels:
        metrics = evaluated[key]
        lines.append(
            f"{label},{mean_sd(metrics['makespan_ms'])},"
            f"{mean_sd(metrics['mean_completion_ms'])},"
            f"{mean_sd(metrics['p95_completion_ms'])},"
            f"{mean_sd(metrics['throughput_tasks_per_s'])}"
        )

    lines.extend(["", "paired difference (candidate − round-robin),metric,mean±sd"])
    comparisons = [
        ("entropy-gated", "entropy-gated"),
        ("adaptive", "adaptive"),
    ]
    metrics = ("makespan_ms", "mean_completion_ms", "p95_completion_ms", "throughput_tasks_per_s")
    for label, key in comparisons:
        for metric in metrics:
            difference = evaluated[key][metric] - evaluated["round-robin"][metric]
            lines.append(f"{label},{metric},{mean_sd(difference)}")
    difference = (
        evaluated["entropy-gated"]["makespan_ms"] - evaluated["adaptive"]["makespan_ms"]
    )
    lines.append(f"entropy-gated − adaptive,makespan_ms,{mean_sd(difference)}")
    lines.append("")
    return lines


def policy_costs(global_cost: PolicyCost) -> dict[str, PolicyCost]:
    return {
        "round-robin": PolicyCost(0.2, 0.0, 0.01, 0.05),
        "static": PolicyCost(0.4, 0.0, 0.01, 0.05),
        "local": PolicyCost(0.5, 0.05, 0.02, 0.05),
        "global": global_cost,
    }


def coarse_scenario(name: str, global_cost: PolicyCost) -> Scenario:
    """Four equiprobable types; L=(0,0,1,1), and G=T."""
    joint = np.zeros((4, 2, 4), dtype=np.float64)
    types = np.arange(4)
    local = np.array([0, 0, 1, 1])
    joint[types, local, types] = 0.25
    service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
    return Scenario(name, joint, service, policy_costs(global_cost))


def independent_zero_information_scenario(name: str, global_cost: PolicyCost) -> Scenario:
    """T uniform; L=G is an independent nonconstant bit, so delta-I is zero."""
    joint = np.zeros((4, 2, 2), dtype=np.float64)
    joint[:, 0, 0] = 0.125
    joint[:, 1, 1] = 0.125
    service = np.array([[10.0, 1.0, 2.0, 1.0], [1.0, 2.0, 1.0, 10.0]])
    return Scenario(name, joint, service, policy_costs(global_cost))


def independent_cost_counterexample_scenario(name: str) -> Scenario:
    """Zero task information; lower included simulated-run cost beats RR."""
    base = independent_zero_information_scenario(name, PolicyCost(0.1, 0.0, 0.0, 0.01))
    costs = {
        "round-robin": PolicyCost(0.2, 0.0, 0.10, 0.05),
        "static": PolicyCost(0.4, 0.0, 0.10, 0.05),
        "local": PolicyCost(0.5, 5.0, 0.02, 0.05),
        "global": PolicyCost(0.1, 0.0, 0.0, 0.01),
    }
    return Scenario(name, base.joint_pmf, base.service_ms, costs)


def main() -> None:
    scenarios = [
        coarse_scenario("low-overhead", PolicyCost(1.0, 0.10, 0.05, 0.10)),
        coarse_scenario("high-overhead", PolicyCost(5.0, 2.0, 0.50, 0.20)),
        independent_zero_information_scenario(
            "independent-zero-information", PolicyCost(5.0, 2.0, 0.50, 0.20)
        ),
        independent_cost_counterexample_scenario("zero-information-cost-counterexample"),
    ]
    lines = [
        "Two-worker distributed-assignment simulator",
        "32 batches × 20,000 tasks; common random support rows across policies",
        "Times are ms; throughput is tasks/s; mean±sd is across batches",
        "Offline PMF/service/cost estimates only; no evaluation-based controller selection",
        "Negative latency differences favor the candidate; "
        "positive throughput differences favor it",
        "",
    ]
    for scenario in scenarios:
        lines.extend(run_scenario(scenario))
    output = "\n".join(lines).rstrip() + "\n"
    RESULTS.mkdir(exist_ok=True)
    (RESULTS / "distributed_assignment_simulator.txt").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
```

### A.6 Tests, reproduction, and complete output

The separate complete test suite is
[`scripts/test_distributed_assignment_simulator.py`](../scripts/test_distributed_assignment_simulator.py).
Its 15 tests cover closed-form entropy values, independent nonconstant and constant
observations, a deterministic target, identical service rows, low/high-overhead
selection, per-batch benefit units, the zero-information counterexample,
reproducibility, common random numbers, simulation accounting, odd and singleton
batch counts, an independent brute-force decoder comparison, and mean-field estimates
versus simulated means. Separate post-hoc checks report per-seed full-order agreement
or disagreement.

From the repository root:

```bash
scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py
scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
```

All 15 tests passed. The simulator wrote
[`results/distributed_assignment_simulator.txt`](../results/distributed_assignment_simulator.txt).
Its complete contents are reproduced here:

```text
Two-worker distributed-assignment simulator
32 batches × 20,000 tasks; common random support rows across policies
Times are ms; throughput is tasks/s; mean±sd is across batches
Offline PMF/service/cost estimates only; no evaluation-based controller selection
Negative latency differences favor the candidate; positive throughput differences favor it

## low-overhead
H(T)=1.386294361 nats; H(L)=0.693147181; I(T;L)=0.693147181; I(T;(L,G))=1.386294361; delta-I=0.693147181
estimated global benefit vs best non-global=4199.450 ms/batch; global admitted=True; adaptive selects global; entropy-gated selects global
Offline estimates ms/batch: round-robin=35100.250, static=35100.450, local=15700.550, global=11501.100
main ranking agreement=True; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'round-robin', 'static')
static worker-0 count=10000/20000; round-robin worker-0 count=10000; local decoder=[1, 0]; global decoder=[1, 0, 1, 0]

policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd
ranking check seed=11 agreement=False; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'static', 'round-robin')
ranking check seed=101 agreement=True; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'round-robin', 'static')
ranking check seed=1009 agreement=False; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'static', 'round-robin')
ranking check seed=10007 agreement=False; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'static', 'round-robin')
ranking check seed=100003 agreement=True; estimated=('global', 'local', 'round-robin', 'static'); simulated=('global', 'local', 'round-robin', 'static')
round-robin,35219.781 ± 248.615,17522.770 ± 105.862,33292.882 ± 237.709,567.890 ± 4.008
static,35250.544 ± 352.684,17513.615 ± 179.652,33286.589 ± 291.038,567.422 ± 5.671
local,15817.572 ± 85.993,7851.974 ± 16.471,14919.616 ± 29.170,1264.453 ± 6.854
global,11550.011 ± 35.958,5751.733 ± 0.221,10926.057 ± 0.000,1731.616 ± 5.375
adaptive→global,11550.011 ± 35.958,5751.733 ± 0.221,10926.057 ± 0.000,1731.616 ± 5.375
entropy-gated→global,11550.011 ± 35.958,5751.733 ± 0.221,10926.057 ± 0.000,1731.616 ± 5.375

paired difference (candidate − round-robin),metric,mean±sd
entropy-gated,makespan_ms,-23669.770 ± 249.380
entropy-gated,mean_completion_ms,-11771.036 ± 105.848
entropy-gated,p95_completion_ms,-22366.824 ± 237.709
entropy-gated,throughput_tasks_per_s,1163.726 ± 6.538
adaptive,makespan_ms,-23669.770 ± 249.380
adaptive,mean_completion_ms,-11771.036 ± 105.848
adaptive,p95_completion_ms,-22366.824 ± 237.709
adaptive,throughput_tasks_per_s,1163.726 ± 6.538
entropy-gated − adaptive,makespan_ms,0.000 ± 0.000

## high-overhead
H(T)=1.386294361 nats; H(L)=0.693147181; I(T;L)=0.693147181; I(T;(L,G))=1.386294361; delta-I=0.693147181
estimated global benefit vs best non-global=-19304.650 ms/batch; global admitted=False; adaptive selects local; entropy-gated selects local
Offline estimates ms/batch: round-robin=35100.250, static=35100.450, local=15700.550, global=35005.200
main ranking agreement=True; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'global', 'round-robin', 'static')
static worker-0 count=10000/20000; round-robin worker-0 count=10000; local decoder=[1, 0]; global decoder=[1, 0, 1, 0]

policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd
ranking check seed=11 agreement=False; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'static', 'round-robin', 'global')
ranking check seed=101 agreement=False; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'round-robin', 'static', 'global')
ranking check seed=1009 agreement=False; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'static', 'global', 'round-robin')
ranking check seed=10007 agreement=False; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'global', 'static', 'round-robin')
ranking check seed=100003 agreement=False; estimated=('local', 'global', 'round-robin', 'static'); simulated=('local', 'round-robin', 'global', 'static')
round-robin,35219.781 ± 248.615,17522.770 ± 105.862,33292.882 ± 237.709,567.890 ± 4.008
static,35250.544 ± 352.684,17513.615 ± 179.652,33286.589 ± 291.038,567.422 ± 5.671
local,15817.572 ± 85.993,7851.974 ± 16.471,14919.616 ± 29.170,1264.453 ± 6.854
global,35154.059 ± 109.437,17507.232 ± 0.671,33255.175 ± 0.000,568.930 ± 1.766
adaptive→local,15817.572 ± 85.993,7851.974 ± 16.471,14919.616 ± 29.170,1264.453 ± 6.854
entropy-gated→local,15817.572 ± 85.993,7851.974 ± 16.471,14919.616 ± 29.170,1264.453 ± 6.854

paired difference (candidate − round-robin),metric,mean±sd
entropy-gated,makespan_ms,-19402.209 ± 276.869
entropy-gated,mean_completion_ms,-9670.796 ± 112.397
entropy-gated,p95_completion_ms,-18373.266 ± 249.091
entropy-gated,throughput_tasks_per_s,696.563 ± 8.510
adaptive,makespan_ms,-19402.209 ± 276.869
adaptive,mean_completion_ms,-9670.796 ± 112.397
adaptive,p95_completion_ms,-18373.266 ± 249.091
adaptive,throughput_tasks_per_s,696.563 ± 8.510
entropy-gated − adaptive,makespan_ms,0.000 ± 0.000

## independent-zero-information
H(T)=1.386294361 nats; H(L)=0.693147181; I(T;L)=0.000000000; I(T;(L,G))=0.000000000; delta-I=0.000000000
estimated global benefit vs best non-global=-24904.950 ms/batch; global admitted=False; adaptive selects round-robin; entropy-gated selects round-robin
Offline estimates ms/batch: round-robin=35100.250, static=35100.450, local=35700.550, global=60005.200
main ranking agreement=True; estimated=('round-robin', 'static', 'local', 'global'); simulated=('round-robin', 'static', 'local', 'global')
static worker-0 count=10000/20000; round-robin worker-0 count=10000; local decoder=[1, 0]; global decoder=[1, 0]

policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd
ranking check seed=11 agreement=False; estimated=('round-robin', 'static', 'local', 'global'); simulated=('static', 'round-robin', 'local', 'global')
ranking check seed=101 agreement=True; estimated=('round-robin', 'static', 'local', 'global'); simulated=('round-robin', 'static', 'local', 'global')
ranking check seed=1009 agreement=False; estimated=('round-robin', 'static', 'local', 'global'); simulated=('static', 'round-robin', 'local', 'global')
ranking check seed=10007 agreement=False; estimated=('round-robin', 'static', 'local', 'global'); simulated=('static', 'round-robin', 'local', 'global')
ranking check seed=100003 agreement=True; estimated=('round-robin', 'static', 'local', 'global'); simulated=('round-robin', 'static', 'local', 'global')
round-robin,35219.781 ± 248.615,17522.770 ± 105.862,33292.882 ± 237.709,567.890 ± 4.008
static,35250.544 ± 352.684,17513.615 ± 179.652,33286.589 ± 291.038,567.422 ± 5.671
local,36023.054 ± 286.486,17904.313 ± 138.497,33944.551 ± 222.335,555.234 ± 4.412
global,60443.403 ± 318.118,30060.660 ± 138.228,57028.789 ± 227.375,330.897 ± 1.743
adaptive→round-robin,35219.781 ± 248.615,17522.770 ± 105.862,33292.882 ± 237.709,567.890 ± 4.008
entropy-gated→round-robin,35219.781 ± 248.615,17522.770 ± 105.862,33292.882 ± 237.709,567.890 ± 4.008

paired difference (candidate − round-robin),metric,mean±sd
entropy-gated,makespan_ms,0.000 ± 0.000
entropy-gated,mean_completion_ms,0.000 ± 0.000
entropy-gated,p95_completion_ms,0.000 ± 0.000
entropy-gated,throughput_tasks_per_s,0.000 ± 0.000
adaptive,makespan_ms,0.000 ± 0.000
adaptive,mean_completion_ms,0.000 ± 0.000
adaptive,p95_completion_ms,0.000 ± 0.000
adaptive,throughput_tasks_per_s,0.000 ± 0.000
entropy-gated − adaptive,makespan_ms,0.000 ± 0.000

## zero-information-cost-counterexample
H(T)=1.386294361 nats; H(L)=0.693147181; I(T;L)=0.000000000; I(T;(L,G))=0.000000000; delta-I=0.000000000
estimated global benefit vs best non-global=1000.140 ms/batch; global admitted=False; adaptive selects global; entropy-gated selects round-robin
Offline estimates ms/batch: round-robin=36000.250, static=36000.450, local=85200.550, global=35000.110
main ranking agreement=True; estimated=('global', 'round-robin', 'static', 'local'); simulated=('global', 'round-robin', 'static', 'local')
static worker-0 count=10000/20000; round-robin worker-0 count=10000; local decoder=[1, 0]; global decoder=[1, 0]

policy,makespan_ms_mean±sd,mean_completion_ms_mean±sd,p95_completion_ms_mean±sd,throughput_tasks_per_s_mean±sd
ranking check seed=11 agreement=False; estimated=('global', 'round-robin', 'static', 'local'); simulated=('global', 'static', 'round-robin', 'local')
ranking check seed=101 agreement=True; estimated=('global', 'round-robin', 'static', 'local'); simulated=('global', 'round-robin', 'static', 'local')
ranking check seed=1009 agreement=False; estimated=('global', 'round-robin', 'static', 'local'); simulated=('global', 'static', 'round-robin', 'local')
ranking check seed=10007 agreement=False; estimated=('global', 'round-robin', 'static', 'local'); simulated=('global', 'static', 'round-robin', 'local')
ranking check seed=100003 agreement=False; estimated=('global', 'round-robin', 'static', 'local'); simulated=('round-robin', 'global', 'static', 'local')
round-robin,36119.781 ± 248.615,17972.815 ± 105.862,34148.209 ± 237.461,553.739 ± 3.811
static,36150.544 ± 352.684,17963.660 ± 179.652,34141.872 ± 291.893,553.293 ± 5.392
local,85765.777 ± 391.067,42658.076 ± 137.954,80963.417 ± 227.317,233.198 ± 1.064
global,35319.423 ± 286.366,17553.860 ± 138.505,33279.020 ± 222.934,566.297 ± 4.587
adaptive→global,35319.423 ± 286.366,17553.860 ± 138.505,33279.020 ± 222.934,566.297 ± 4.587
entropy-gated→round-robin,36119.781 ± 248.615,17972.815 ± 105.862,34148.209 ± 237.461,553.739 ± 3.811

paired difference (candidate − round-robin),metric,mean±sd
entropy-gated,makespan_ms,0.000 ± 0.000
entropy-gated,mean_completion_ms,0.000 ± 0.000
entropy-gated,p95_completion_ms,0.000 ± 0.000
entropy-gated,throughput_tasks_per_s,0.000 ± 0.000
adaptive,makespan_ms,-800.359 ± 355.474
adaptive,mean_completion_ms,-418.955 ± 182.185
adaptive,p95_completion_ms,-869.188 ± 322.710
adaptive,throughput_tasks_per_s,12.558 ± 5.598
entropy-gated − adaptive,makespan_ms,800.359 ± 355.474
```
