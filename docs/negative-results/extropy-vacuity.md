# Negative Result: Prime-Reveal Extropy Is Vacuous Under Lebesgue Measure

**Status: Theorem A [Formal]; Theorem B [Known]**

## Theorem A — vacuity

`BitMeasure.extropy_primeReveal_eq_top` proves:

```lean
theorem extropy_primeReveal_eq_top (x : ℝ) (hP : (primeSpectrumOfReal x).Nonempty)
    {n : ℕ} (hn : 1 ≤ n) :
    extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x n) realMeasure = ⊤
```

For a spectrum prime `p`, the fiber constrains the bits at positions
`p, p², p³, …`. These are infinitely many independent bit constraints under
`realMeasure`, so the fiber has measure zero.

## Consequence

The signal is `⊤` for finite and infinite spectra alike whenever the spectrum is
nonempty. It cannot distinguish e−2 or π−3 from finite-spectrum exceptions.

This is a useful negative result: measure-theoretic arguments under this
non-atomic measure cannot settle the pointwise question. `AtomicEntropy.lean`
develops the different positive-PMF regime, where extropy is finite, but that
regime does not itself prove infinitude.

## Theorem B — almost-everywhere full spectrum

**[Known]** Under `realMeasure`, almost every `y ∈ [0,1]` has full prime
spectrum. For each prime `p`, excluding `p` requires all bits at positions
`p, 2p, 3p, …` to be zero, an event of measure zero. A countable union over
primes remains measure zero.

This almost-everywhere statement is not formalized in the included Lean modules.
It concerns generic reals and says nothing by itself about the measure-zero
points e−2 and π−3.
