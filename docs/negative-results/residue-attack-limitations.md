# Negative Result: Limits of the Residue-Theorem Attack

**Status: [Formal] dictionary; [Known] complex-analytic obstruction**

`WitnessZeta.lean` constructs `G_x(s) = Σ_{p ∈ spectrum(x)} p⁻ˢ` and proves its
basic summation and partial-sum properties. In particular, at `s = 0` the partial
sums count spectrum primes, and unbounded counts are equivalent to an infinite
spectrum. **[Formal]**

This dictionary does not prove that the counts are unbounded.

For the proposed power-series attack, the Pólya–Carlson theorem says that a power
series with integer coefficients and radius of convergence 1 is either rational
or has the unit circle as a natural boundary. **[Known]** For irrational `x`, the
associated bit series is not rational, so the proposed continuation past the unit
circle is obstructed.

A residue computation also needs an independent second representation of the
function. Supplying that representation would already require substantial
knowledge of the digit structure—the original problem. The formal construction is
therefore useful as a dictionary and as a clarification of the obstacle, not as a
proof of infinitude.
