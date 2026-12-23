# Negative Result: Mutual Information Is Not Task Utility

**Status: [Formal]**

`EntropyAI.mutualInformation_comp_injective` proves that every injective recoding
`g` of a target satisfies:

```text
I(target; g ∘ target) = H(target).
```

Therefore an invertible label flip can preserve all mutual information while
being wrong on every task.

`EntropyAIExample.lean` Lean-checks the concrete `alwaysWrong` model:

```text
accuracy = 0
mutual information = expectedSurprisal uniformFour target
```

The numerical cross-check also gives this model the best MI/cost ratio in the toy
example. Consequently, MI/cost must not be used as a stand-alone model-selection
metric. Accuracy or an explicit task-weighted utility is required; mutual
information is a secondary diagnostic.
