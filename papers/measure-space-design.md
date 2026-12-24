# Measure-Space Design for Static Decision Applications

**Scott G. Small**
Prepared with **Mistral Vibe**, Mistral AI
Date: 2026-12-24
Status: **independent mathematical and application reviews completed; static finite scope**

**Scope.** The new propositions concern finite **discrete** environment, observation,
and action measurable spaces (all singletons measurable); static, one-shot, non-causal
decisions; and explicitly stated decoder and feasibility classes. Section 6 is an
evaluation framework, not a general deployable optimization algorithm. Dynamic, causal,
continuous, and estimated-model extensions
are identified as open problems rather than implied by the proofs.

Evidence labels: **[Definition]** new terminology; **[Proof]** a proof written out in
this document, not a Lean kernel check; **[Known]** established background;
**[Interpretation]** modeling guidance; **[Conjecture]** an unproved research claim.
Existing Lean results are identified separately.

## Abstract

We develop a theory for designing the measure space used by a static decision
application. The central distinction is between the **environment measure**, which
describes the application, and the **measurement measure**, which is induced by that
environment and a chosen observation map or kernel. A measurement measure cannot be
chosen independently without risking a model of a different application.

For finite utility-relevant state `S`, action set `A`, utility `u(a,s)`, decoder class
`Π`, lifecycle cost `C`, and risk `R`, a design is evaluated by

\[
V_d^*=\sup_{\pi\in\Pi_d}
 \left(G_d(\pi)-C_d(\pi)-\lambda R_d(\pi)\right),
\]

subject to explicit feasibility constraints. The design problem maximizes net decision
value over measurement maps, observed σ-algebras, decoder classes, and acquisition
policies. Information measures constrain or diagnose this objective; they do not
replace it.

We prove finite utility and information bounds for deterministic post-processing, a
sufficient-statistic value-preservation result, joint-law isomorphism invariance, and a
per-decoder cost-risk-feasibility dominance criterion. Counterexamples show that equal
observation entropy can accompany different values, that individually useless
measurements can be jointly valuable, and that zero target mutual information does not
universally imply zero net value. We classify application properties that drive the
optimization, properties that are insufficient by themselves, and properties that are
invariant only under stated conditions.

## 1. Environment and measurement are different measure spaces

### 1.1 Finite environment model **[Definition]**

Let \(S\) be a finite environment set with law `P`. The state \(s\in S\) contains
everything relevant to the static decision, including:

- a target or requirement `T`;
- other utility-relevant variables `Z`, such as latency, correctness, queue state,
  risk, or user context;
- variables that affect measurement and coordination costs.

Write \(S=(T,Z)\) when that decomposition is useful. The environment law `P` may be
known or estimated. It is not a free design variable if the model is to remain faithful
to the application. Nonstationarity requires time-indexed laws or time in the state and
is outside the static propositions below.

### 1.2 Measurement design and induced joint law **[Definition]**

A measurement design `d` specifies:

1. a finite observation space \((X_d,\Sigma_d)\);
2. a measurable deterministic map \(f_d:S\to X_d\), or a probability kernel
   \(K_d(\cdot\mid s)\) on \(X_d\);
3. a feasible decoder class \(\Pi_d\);
4. an acquisition policy saying when and where the observation is obtained;
5. acquisition, communication, computation, synchronization, and calibration costs.

All observation σ-algebras here are discrete, so point PMFs and pointwise decoder
kernels are defined. For a general finite measurable space, quotienting by atoms gives
a discrete quotient whose event σ-algebra is isomorphic to the original event
σ-algebra; measurable decoders factor through the quotient. This preserves gross value
when decoder classes and joint laws are transported, but representation-dependent costs
and constraints must be checked separately. Coarser observations are represented by
quotient maps, coarser partitions, and restricted decoder classes rather than by point
masses on non-measurable singletons.

For deterministic \(f_d\), the measurement marginal is the pushforward

\[
\mu_d(B)=P(f_d^{-1}(B)),\qquad B\in\Sigma_d.
\]

For a kernel, \(\mu_d(B)=\sum_sP(s)K_d(B\mid s)\). More importantly, the joint law is

\[
Q_d(C)=\sum_{s\in S}P(s)\sum_{x\in X_d}K_d(x\mid s)\mathbf 1_C(s,x),
\]

with \(K_d(x\mid s)=\mathbf 1\{x=f_d(s)\}\) in the deterministic case. Decision value
depends on \(Q_d\), not merely on the marginal \(\mu_d\).

For deterministic measurements, observed environment events are
\(f_d^{-1}(\Sigma_d)\). A stochastic kernel does not generally partition environment
states into exactly distinguishable events.

**Consequence.** Optimizing \((X_d,\Sigma_d,\mu_d)\) without reference to `P` and
\(f_d\) or \(K_d\) can optimize a fictional application. Robust design instead uses a
family of joint laws \(Q_{d,\theta}\) induced by plausible environment laws and kernels.

## 2. Net decision value and value of information

### 2.1 Actions, decoders, and gross value **[Definition]**

Let `A` be a finite action set and let \(u:A\times S\to\mathbb R\) be utility; finiteness
supplies the required integrability. A decoder may be deterministic or an action kernel
\(\pi(a\mid x)\). Gross value includes decoder randomness explicitly:

\[
G_d(\pi)=\sum_{s,x,a}Q_d(s,x)\,\pi(a\mid x)\,u(a,s).
\]

A deterministic decoder is the special case \(\pi(a\mid x)=\mathbf 1\{a=\pi(x)\}\).
The target `T` used for mutual information need not contain all utility-relevant state.
If utility depends on `Z` as well as `T`, a target containing only `T` can omit value.

### 2.2 Cost, risk, and feasibility **[Definition]**

Let \(C_d(\pi)\) be lifecycle cost and \(R_d(\pi)\) an explicitly chosen risk functional.
Cost components are functions of the same design and decoder:

\[
C_d(\pi)=C_{\mathrm{acquire}}+C_{\mathrm{communicate}}+C_{\mathrm{compute}}
 +C_{\mathrm{synchronize}}+C_{\mathrm{calibrate}}^{\mathrm{amortized}}.
\]

Every component must use a compatible timeline. Net value and its optimum are

\[
V_d(\pi)=G_d(\pi)-C_d(\pi)-\lambda R_d(\pi),
\qquad
V_d^*=\sup_{\pi\in\Pi_d}V_d(\pi),
\]

where \(\Pi_d\) includes all hard feasibility constraints and \(\lambda\ge0\). The design
supremum is \(\sup_{d\in\mathcal D}V_d^*\); a maximizer \(d^*\) is asserted only when
attainment is established.

For deployment cost evaluation over a common horizon `H` and workload `w`, a more
explicit accounting identity is

\[
C_d(\pi;H,w)=F_d(H,w)+
 \sum_{t=1}^{H}\mathbb E[c_{d,t}(\pi,H_t,S_t,X_t)]
 +C_d^{\mathrm{cal/monitor/recal}}(H,w).
\]

Here \(F_d\) includes fixed/shared costs, and the final term includes calibration,
monitoring, recalibration, capacity, and failure costs. The static propositions use the
one-shot case. Division by task count is for reporting on a fixed workload only;
capacity, cross-task coupling, and sensitivity to horizon, batch size, and utilization
must also be reported.

### 2.3 Value of information and optimizer conventions **[Definition]**

For an incumbent design `0` using `L` and candidate design `1` using `(L,X)`, define

\[
\operatorname{VOI}(X\mid L)=V_1^*-V_0^*.
\]

Each net value includes its own full lifecycle cost, so candidate acquisition cost is
charged exactly once. When net-value optimizers \(\pi_1\) and \(\pi_0\) are attained,
define differences using that **same decoder pair**:

\[
\Delta G=G_1(\pi_1)-G_0(\pi_0),\quad
\Delta C=C_1(\pi_1)-C_0(\pi_0),\quad
\Delta R=R_1(\pi_1)-R_0(\pi_0),
\]

and then \(\operatorname{VOI}=\Delta G-\Delta C-\lambda\Delta R\). Without attainment,
use \(\varepsilon\)-optimal decoders and corresponding bounds; independently optimized
gross values or cost minima do not generally decompose a difference of suprema.

Under an exact model and the stated optimizer conventions, adoption is beneficial
exactly when VOI is positive. Estimated VOI also carries statistical and optimizer
uncertainty, so a positive estimate alone is not an exact deployability guarantee.
Mutual-information gain \(\Delta I\) is a diagnostic, not VOI.

## 3. Information orderings and value orderings

### 3.1 Deterministic post-processing **[Proof]**

**Proposition 1.** Let \(Y=g(X)\) for measurable `g` on finite spaces. Then

\[
I(S;Y)\le I(S;X).
\]

If every feasible decoder of `Y` can be composed with `g` to produce a feasible decoder
of `X`, and acquisition costs and constraints are unchanged, then optimal gross value
also satisfies \(G_Y^*\le G_X^*\).

**Proof.** The mutual-information statement is the finite data-processing inequality;
the repository proves it as `EntropyAI.mutualInformation_postprocess_le`. For value,
every action kernel \(\pi_Y(a\mid y)\) induces
\((\pi_Y\circ g)(a\mid x)=\pi_Y(a\mid g(x))\), with identical actions and gross value;
with deterministic decoders given by the usual function composition \(x\mapsto\pi_Y(g(x))\).
The composition hypothesis makes this decoder feasible for `X`, so the supremum over
the larger feasible class cannot be smaller. ∎

Refinement cannot hurt gross value under these hypotheses, but it can hurt net value
through acquisition, communication, computation, or synchronization cost.

### 3.2 Blackwell order **[Known]**

For finite decision problems with a common environment law, utility-relevant state,
and feasible action set, `X` **Blackwell-dominates** `Y` when `Y` is a garbling of `X`:
the Markov structure is \(S\to X\to Y\). Under the usual unrestricted, possibly
randomized decision rules, Blackwell's theorem gives \(G_X^*\ge G_Y^*\) for every
finite utility problem. Restricted decoder classes can invalidate that conclusion.

Mutual garbling can occur between distinct experiments. Blackwell dominance is therefore
a **preorder**, becoming a partial order only after quotienting by Blackwell equivalence.
It does not include lifecycle costs.

Reference: D. Blackwell, “Equivalent Comparisons of Experiments,” *Annals of
Mathematical Statistics* 24(2), 1953.

### 3.3 Sufficient statistics preserve optimal value **[Proof]**

**Proposition 2.** On finite spaces, let \(Y=g(X)\). Suppose that, whenever the
conditioning events have positive probability,

\[
\Pr(S=s\mid X=x)=\Pr(S=s\mid Y=y),\qquad y=g(x),
\]

for every `s`. Then \(G_X^*=G_Y^*\) for the same finite action set and unrestricted
measurable decoders.

**Proof.** For every action `a`, conditional expected utilities under `X=x` and `Y=y`
are equal by the conditional-PMF hypothesis. Since `A` is finite, a maximizing action
exists; no measurable-selection theorem is needed. The conditional maximum and its
value therefore agree under either observation. Taking expectations preserves optimal
gross value. ∎

This justifies merging observation states with identical utility-relevant conditional
laws. If those laws differ, merging can destroy value.

**Example.** Let `S` be a uniform bit and `Z` an independent uniform bit. Take
\(X=(S,Z)\) and \(Y=S\). For the action “predict `S`,” with utility one for a correct
prediction and zero otherwise, the optimal value is one under both `X` and `Y`; a
constant decoder has value `1/2`. Yet \(H(X)=2\log2\) while \(H(Y)=\log2\). The extra
bit increases observation entropy without increasing optimal value, and merging it can
reduce cost without loss. ∎

### 3.4 Joint-law isomorphism invariance **[Proof]**

**Proposition 3.** Let \(\phi:X\to X'\) be a bimeasurable bijection and let \(Q_X\) and
\(Q_{X'}\) be the joint laws of \((S,X)\) and \((S,X')\). Suppose

\[
Q_{X'}=(\mathrm{id}_S,\phi)_*Q_X,
\]

with unchanged utility, and with decoder classes, every cost, risk, acquisition policy,
and hard constraint transforming equivariantly. Then optimal net value is unchanged.

**Proof.** Every action kernel \(\pi(a\mid x)\) corresponds to
\(\pi'(a\mid x')=\pi(a\mid\phi^{-1}(x'))\), with the inverse correspondence obtained
using \(\phi\); deterministic decoders compose as ordinary functions. Preservation of the **joint** law,
not merely the observation marginal, preserves every gross-value integral. Equivariance
preserves every other objective term and feasibility. Hence the suprema are equal. ∎

Preserving only the observation marginal is insufficient: an independent bit and a
perfect copy of `S` can have the same uniform marginal but different decision values.
Relabeling environment states `S` requires a separate equivariant transformation of the
environment law, utility, measurement map or kernel, and constraints; observation-space
isomorphism alone does not cover it.

### 3.5 Cost-risk-feasibility dominance **[Proof]**

**Proposition 4.** Suppose that for every feasible \(d_B\) decoder \(\pi\), there is a
feasible \(d_A\) decoder \(\widehat\pi\) satisfying

\[
G_{d_A}(\widehat\pi)\ge G_{d_B}(\pi),\qquad
C_{d_A}(\widehat\pi)\le C_{d_B}(\pi),\qquad
R_{d_A}(\widehat\pi)\le R_{d_B}(\pi).
\]

Then \(V_{d_A}^*\ge V_{d_B}^*\). At an attained \(d_B\)-optimal decoder \(\pi^*\), let
\(\widehat{\pi^*}\) be its feasible \(d_A\)-simulation and define

\[
\begin{aligned}
\Delta G&=G_{d_A}(\widehat{\pi^*})-G_{d_B}(\pi^*),\\
\Delta C&=C_{d_A}(\widehat{\pi^*})-C_{d_B}(\pi^*),\\
\Delta R&=R_{d_A}(\widehat{\pi^*})-R_{d_B}(\pi^*).
\end{aligned}
\]

If \(\Delta G-\Delta C-\lambda\Delta R>0\), then \(V_{d_A}^*>V_{d_B}^*\).

**Proof.** Simulate every feasible \(d_B\) decoder under \(d_A\). Each simulated net value
is no smaller, so \(V_{d_A}^*\ge V_{d_B}^*\). At the attained \(d_B\) optimum,

\[
V_{d_A}(\widehat{\pi^*})-V_{d_B}(\pi^*)
=\Delta G-\Delta C-\lambda\Delta R>0,
\]

so \(d_A\) has a feasible decoder with strictly greater net value. Strict improvement at
an arbitrary nonoptimal decoder would not suffice. ∎

When information, cost, risk, or feasibility moves in opposite directions, neither
design need dominate; application utilities, constraints, and weights determine choice.

## 4. Why entropy and greedy design are insufficient

### 4.1 Equal entropy need not mean equal value **[Proof]**

Let `T` be a uniform bit, \(X_1=T\), and \(X_2\) an independent uniform bit. Let
\(A=\{0,1\}\), \(u(a,t)=\mathbf 1\{a=t\}\), costs and risk be zero, and decoders be
unrestricted. Then

\[
H(X_1)=H(X_2)=\log2,
\]

but \(I(T;X_1)=\log2\), \(I(T;X_2)=0\), \(G_{X_1}^*=1\), and \(G_{X_2}^*=1/2\).
Even with identical alphabets and costs, observation entropy alone does not determine
decision value. ∎

### 4.2 Individual zero information can be jointly valuable **[Proof]**

Let \(X_1,X_2\) be independent uniform bits and \(T=X_1\oplus X_2\). Use the same
prediction utility and unrestricted decoder convention as Section 4.1. Conditional on
either bit alone, `T` remains uniform,
so

\[
I(T;X_1)=I(T;X_2)=0,\qquad G_{X_1}^*=G_{X_2}^*=\tfrac12.
\]

The pair determines `T`, so \(I(T;(X_1,X_2))=\log2\) and \(G_{X_1,X_2}^*=1\).
Define \(f(E)=I(T;X_E)\) with \(f(\varnothing)=0\). Then

\[
f(\{1\})+f(\{2\})=0
 <f(\{1,2\})+f(\varnothing)=\log2,
\]

violating submodularity. A greedy rule using only standalone gains can stop at zero,
although the pair is valuable. Standalone gains need not add; here the chain rule gives
\(I(T;X_2\mid X_1)=\log2\). ∎

### 4.3 Zero target information does not universally imply zero net value **[Proof]**

On finite spaces, suppose \(u(a,S)=\widetilde u(a,T)\), the feasible action set and
constraints are unchanged, and let \(\Pi_0\) and \(\Pi_1\) contain the incumbent
`L`-decoders and candidate `(L,X)`-decoders. Assume either that both classes are
unrestricted or that both of these simulation conditions hold:

1. Every \(\pi_0\in\Pi_0\) has an `X`-ignoring extension in \(\Pi_1\), defined by
   \((\pi_0\circ\operatorname{proj}_L)(a\mid l,x)=\pi_0(a\mid l)\).
2. Every \(\pi_1\in\Pi_1\) has a feasible \(\pi_0\in\Pi_0\) with
   \(G_0(\pi_0)\ge G_1(\pi_1)\).

If \(I(T;X\mid L)=0\), then `T` and `X` are conditionally independent given `L`, so,
whenever the conditioning events have positive probability,

\[
\Pr(T=t\mid L=l,X=x)=\Pr(T=t\mid L=l).
\]

For unrestricted action kernels, condition 2 is witnessed, whenever \(\Pr(L=l)>0\), by

\[
\bar\pi_1(a\mid l)=\sum_x\Pr(X=x\mid L=l)\,\pi_1(a\mid l,x),
\]

and conditional independence gives \(G_1(\pi_1)=G_0(\bar\pi_1)\). Condition 1 preserves
gross value by ignoring `X`. Thus unrestricted classes, or restricted classes satisfying
conditions 1–2, have \(G_{L,X}^*=G_L^*\). Costs are irrelevant to this **gross**-value
statement.

Net value can nevertheless improve through cost. For a complete example, let `T` be
uniform on \(\{0,1\}\), let `L` be constant, and let `X` be an independent uniform bit.
Use \(A=\{0,1\}\), \(u(a,t)=\mathbf 1\{a=t\}\), unrestricted decoders, and zero risk.
Then \(I(T;X\mid L)=I(T;X)=0\) and \(\Pr(T=t\mid L,X)=1/2\), so both gross optima are
\(1/2\). If \(C_L=2\) and \(C_{L,X}=1\), with each cost constant across decoders, then

\[
\operatorname{VOI}
 =V_{L,X}^*-V_L^*
 =(\tfrac12-1)-(\tfrac12-2)=1>0.
\]

Thus `X` has no target information, and the candidate design has lower stipulated net
cost. Utility can also depend on another variable `Z`, and design-dependent feasibility,
synchronization costs, or risk can change net value. Queues and feedback require dynamic
extensions. Thus zero target MI implies zero gross gain only under the stated hypotheses,
not zero net value in general. The simulator’s example with lower included simulated-run
cost is a computational illustration, not evidence of full-lifecycle VOI or a substitute
for this proof. ∎

## 5. Which application properties affect the optimization?

### 5.1 Properties that directly affect the static design problem

| Application property | Why it changes the optimum |
|---|---|
| Utility-relevant joint law of `(S,X)` | Determines conditional actions, information, and gross value |
| Utility or loss function | Determines which errors and improvements matter |
| Target granularity | A coarse target can omit utility-relevant state |
| Action set, decoder class, and feasibility | Determines whether information can become value |
| Acquisition and communication technology | Determines observable and resolution costs |
| Computation and memory constraints | Can favor a coarser σ-algebra or simpler decoder |
| Fixed/shared costs, capacity, and cross-task coupling | Changes dominance and amortization |
| Batch size and amortization | Changes per-task assignment and synchronization cost |
| Latency, reliability, and tail requirements | Can dominate average-case information value |
| Feature interactions | Creates complementarity and defeats greedy selection |
| Calibration sample size and estimation error | Changes confidence in the joint law |
| Missingness, censoring, and selection bias | Changes the observed joint law and feasible inference |
| Uncertainty in utility, cost, risk, or constraints | Changes robust value and feasible designs |
| Support uncertainty | Changes whether apparently null states can be ignored |
| Privacy, fairness, legal, or security constraints | Restricts feasible measurements and decoders |

### 5.2 Properties requiring a dynamic or causal scope extension

| Property | Why the static theory is insufficient |
|---|---|
| Arrivals, queues, feedback, and finite horizons | Requires histories and history-dependent acquisition/decoder kernels |
| Nonstationarity and drift | Requires time-indexed laws and re-estimation policy |
| Measurement or communication changing the environment | Requires action-dependent transitions, not a fixed joint law |
| Monitoring and redesign | Reactive evaluation is not dynamic optimization; requires a sequential objective |

These properties can be decisive for an application, but they are not silently covered
by the static propositions.

### 5.3 Properties that are insufficient by themselves

| Property | Why it does not determine the optimum |
|---|---|
| Observation entropy `H(X)` | Section 4.1 gives equal entropy with different value |
| Alphabet size or raw resolution | More states need not add utility-relevant information |
| Marginal measurement PMF | The joint law with `S`, not the marginal alone, determines value |
| σ-algebra cardinality | A large measurable space can represent redundant distinctions |
| Average latency or cost alone | Tail risk, amortization, and utility can reverse the choice |
| Mutual information alone | Section 4.3 and lifecycle costs prevent direct value conversion |
| Measurement precision alone | Precision matters only through joint information, utility, and cost |

### 5.4 Invariant or conditionally irrelevant properties

| Property | Precise status |
|---|---|
| Observation labels | Irrelevant only when the joint law and complete objective/constraints transform equivariantly |
| Environment-state labels | Require equivariant transformation of environment law, utility, measurement, and constraints |
| Generators of the same σ-algebra | Irrelevant only with equivalent decoder classes, constraints, and representation-independent costs |
| Logarithm base `> 1` | Changes units, not information order; convert cost coefficients consistently |
| One common positive scale of the entire objective, including `λR` | Leaves the argmax unchanged |
| One common additive constant independent of design and decoder | Leaves the argmax unchanged |
| Zero-probability states | Irrelevant to expectations only when null under every relevant `P`; relevant to worst case, support uncertainty, and positive fibers |
| PMF normalization to total mass one | No design content by itself; conditional structure matters |

“Irrelevant” is always conditional on the joint law, complete objective, and constraints.
A property that does not affect one expectation can affect robust value, implementation
cost, or theorem hypotheses.

## 6. Static evaluation framework, not a general optimization algorithm

These general steps do not by themselves guarantee a global optimum or a deployable
robust algorithm. Section 6.3 states the narrower finite assumptions under which
exhaustive enumeration is exact.

1. **Specify the decision.** Define finite `S`, `A`, `u`, feasibility, risk, and decision
   time. Keep dynamic and causal extensions explicit.
2. **Choose target granularity.** Include every state variable that can change optimal
   action or cost.
3. **Enumerate or approximate candidate designs.** Vary measurement maps or kernels,
   observed σ-algebras, resolution, timing, decoder class, and acquisition policy.
4. **Induce joint laws.** Derive each \(Q_d\) from the environment and measurement map;
   use an uncertainty family when appropriate.
5. **Optimize or bound decoders.** Compute \(V_d^*\), or report approximation error and
   computational budget rather than claiming optimality.
6. **Charge full lifecycle cost on one timeline.** Use the common horizon/workload
   accounting in Section 2.2 and report sensitivity.
7. **Apply per-decoder dominance.** Use Proposition 4’s gross-value, cost, risk, and
   feasibility simulation criterion before any scalarization.
8. **Validate out of sample.** Separate statistical estimation, design selection, and
   final evaluation; report statistical and optimizer uncertainty.
9. **Monitor and revise.** Re-estimate and repeat when the application or technology
   changes, without calling reactive monitoring dynamic optimization.

### 6.1 Evaluation and calibration protocol

- Use training data for joint-law estimation and preprocessing, validation data for all
  design/decoder/dominance selection, and one untouched final test set for reported
  performance.
- Use grouped or entity-aware splits and purge/embargo overlapping temporal windows.
  Fit preprocessing and calibrators only on permitted training folds; use cross-fitting
  where appropriate and rolling-origin evaluation for adaptive extensions.
- Distinguish **instrument calibration** (measurement-kernel adjustment and its cost),
  **statistical estimation** (learning the joint law), and **predictive calibration**
  (assessing probability forecasts). They have different errors and costs.
- Pre-specify the risk functional—such as variance, CVaR, or violation probability—its
  level, \(\lambda\), and hard constraints. Report held-out uncertainty intervals and
  optimizer uncertainty before making adoption claims.

### 6.2 Robust timing and uncertainty

Let \(\theta\in\Theta\) index uncertainty in the environment law, measurement kernel,
utility, costs, risk, constraints, and—in dynamic extensions—dynamics. For each `d` and
\(\theta\), let \(Q_{d,\theta}\) be the joint law induced by the environment and
measurement kernel under \(\theta\), let \(\Pi_d(\theta)\) be the feasible decoder set,
and let \(V_d(\pi;\theta)\) be net value. Define the decoders feasible under every
scenario by

\[
\Pi_d^{\mathrm{rob}}=\bigcap_{\theta\in\Theta}\Pi_d(\theta).
\]

If one design and decoder must be fixed before \(\theta\) is revealed, the robust objective
is

\[
\sup_{d\in\mathcal D}\ \sup_{\pi\in\Pi_d^{\mathrm{rob}}}
\ \inf_{\theta\in\Theta}V_d(\pi;\theta).
\]

The inner supremum is over one decoder feasible in every scenario; take it as
\(-\infty\) if \(\Pi_d^{\mathrm{rob}}\) is empty. If the decoder may instead be
recalibrated after learning \(\theta\), while the design remains fixed, the different
objective is

\[
\sup_{d\in\mathcal D}\ \inf_{\theta\in\Theta}
\ \sup_{\pi\in\Pi_d(\theta)}V_d(\pi;\theta).
\]

That is a worst case of environment-specific optima, not the value of one deployable
fixed decoder. The two orderings of supremum and infimum are not generally equal. Use
`sup`/`inf` unless attainment is proved.

Chance constraints require separate explicit treatment. For example, a requirement
\(\Pr_{Q_{d,\theta},\pi}((S,X,A)\in F)\ge1-\alpha\) must be incorporated into
\(\Pi_d(\theta)\), or into \(\Pi_d^{\mathrm{rob}}\) when it must hold for every
\(\theta\); it does not follow from expected net value alone.

### 6.3 Exact finite special case

Assume one fixed, nonempty, finitely computable model: \(\mathcal D\), all underlying
sets, and every feasible decoder set \(\Pi_d\) are finite; all PMFs, utility, costs, risk,
and constraints are computable with exact arithmetic; and at least one feasible
design–decoder pair exists. Exhaustive enumeration is then an exact optimization
algorithm **under the specified model**:

```text
answer ← None
for d in 𝒟:
    induce Q_d from the environment and measurement map
    for π in Π_d:                       // finite feasible decoders
        v ← G_d(π) − C_d(π) − λR_d(π)
        if answer is None or v > answer.value:
            answer ← (d, π, v)
if answer is None:
    return "no feasible design"
return (answer.design, answer.decoder)
```

Feasibility is already included in \(\Pi_d\). Under the nonemptiness assumption, `answer`
is set; the explicit fallback also handles inputs with no feasible pair. Proposition 4
can prune designs only when its per-decoder simulation hypotheses have actually been
checked. Total work is

\[
\sum_{d\in\mathcal D}\left(
 c_{\mathrm{induce}}(d)+
 \sum_{\pi\in\Pi_d}c_{\mathrm{eval}}(d,\pi)\right),
\]

where the two terms account for inducing the joint law and evaluating a design–decoder
pair. The evaluation count can be exponential in the number of candidate observations.
This is an exact finite algorithm, not a polynomial-time claim and not a guarantee for
estimated models or heuristic searches. Robust infima over \(\Theta\) require a separate
exact method; this algorithm does not compute them.

## 7. Consequences for the task-assignment work

- The discrete σ-algebras and uniform PMFs used in the existing paper are exact
  illustrative choices, not optima derived by this procedure.
- Using full task type rather than only the optimal worker can be necessary when
  utility depends on service magnitude, not just worker identity.
- The simulator’s independent-bit example shows why observation entropy and target
  information must be distinguished.
- Its example with lower included simulated-run cost is a computational illustration for
  Section 4.3, not evidence of full-lifecycle VOI or a substitute for the analytical cost
  counterexample.
- The XOR example explains why greedy observation selection cannot be assumed optimal.
- Mean-field decoder optimization remains a heuristic within this theory; the framework
  defines an objective but does not guarantee that the optimizer finds it.

## 8. Open problems

1. **Computational complexity.** Selecting an optimal observation subset appears
   combinatorial and may be NP-hard in general. **[Conjecture]** A formal reduction,
   tractable special cases, approximation bounds, and baseline algorithms remain open.
2. **Continuous regularity and estimation.** Strengthen the finite results with
   measurable-selection conditions, continuous-space regularity, and estimation-error
   bounds.
3. **Dynamic and causal measurement.** Introduce histories \(H_t\), action-dependent
   transitions, history-dependent kernels, and finite-horizon or discounted objectives.
4. **Robust optimization algorithms.** Develop tractable methods for uncertainty in
   environment laws, kernels, utility, costs, risk, dynamics, and constraints.
5. **Estimated VOI.** Combine statistical and optimizer uncertainty into deployable
   adoption guarantees.
6. **Formal verification.** The new propositions and counterexamples are mathematical
   proofs, not yet Lean-kernel-checked results. Formalizing utility dominance,
   sufficient statistics, joint-law invariance, and the XOR example is future work.

## 9. Conclusion

For static finite decisions, measure-space design chooses an observation map or kernel,
observed σ-algebra, decoder class, and acquisition policy, with joint measurement laws
induced by the application. The objective is net decision value under explicit
feasibility, cost, and risk constraints. Post-processing and Blackwell orderings identify
simulation and gross-value dominance relations; sufficient statistics identify
value-preserving merges; joint-law isomorphism identifies representation invariance; and
per-decoder dominance identifies safe cost-risk improvements.

Application structure matters through joint laws, utility, actions, costs, constraints,
interactions, missingness, and uncertainty. Dynamic and causal structure requires a
larger model. Labels matter only when the complete joint objective is not preserved.
Entropy, alphabet size, marginals, and mutual information are useful diagnostics but are
insufficient objectives by themselves. The theory supports deliberate static measurement
design without promising a universal greedy algorithm, a dynamic optimizer, or an
entropy-maximizing solution.

## References

1. D. Blackwell, “Equivalent Comparisons of Experiments,” *Annals of Mathematical
   Statistics* 24(2):265–272, 1953.
2. C. E. Shannon, “A Mathematical Theory of Communication,” *Bell System Technical
   Journal* 27(3):379–423 and 27(4):623–656, 1948.
3. T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley,
   2006.
4. S. G. Small, “Distributed Task Assignment as Information Refinement Under Cost,”
   project paper, `papers/distributed-task-assignment.md`, 2026.
