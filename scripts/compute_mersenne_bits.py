#!/usr/bin/env python3
"""Rigorous computation of binary digits of e-2 at Mersenne positions.

Computes bit(2^k - 1) of e-2 for k = 1..K (default K=30, i.e. positions up
to 2^30 - 1 ~ 1.07 billion) with a *proof-grade* error analysis, plus the
primitive prime divisors (Zsigmondy) of each 1-bit Mersenne position.

Method
------
e - 2 = sum_{n=2}^inf 1/n!.  For an interval [a, b] define

    Q(a,b) = prod_{i=a}^b i          (so Q(2,N) = N!)
    P(a,b) = sum_{n=a}^b b! / n!     (so P(2,N) = A_N, the Lean `factorialPartialSumNum`)

Then P(a,b)/Q(a,b) = (a-1)! * sum_{n=a}^b 1/n!, and the pair (P, Q) obeys:

    base [n,n]:        P = 1, Q = n
    combine [a,m]+[m+1,b]:  P = P_left*Q_right + P_right,  Q = Q_left*Q_right

This is *binary splitting*: the recursion tree has O(log N) levels and the
total multiplication cost is O(M(B) log N) for B-bit results, instead of the
O(N * B) of a naive left-to-right sum.  Requires gmpy2 (GMP) for fast
multiplication of the ~10^9-bit integers involved at K=30.

Rigorous bit extraction
-----------------------
Let Q_bits = 2^K + GUARD and choose N minimal with (N+1)! > 2^(Q_bits+GUARD).
With W = floor(2^Q_bits * A_N / N!) and tail(e-2 - A_N/N!) < (N+2)/((N+1)!(N+1)):

    V := floor(2^Q_bits * (e-2))  lies in  {W, W+1}

because 2^Q_bits * tail < 2^-63.  W and W+1 agree on every bit above the
trailing-ones run of W, so if W has t <= GUARD trailing ones, all bits at
positions b > t of V equal those of W.  Bit m of e-2 (1-indexed, value 2^-m)
is bit (Q_bits - m) of V; for m <= 2^K - 1 this is >= GUARD + 1 > t, so the
extracted bits are exact.  (If t > GUARD — probability ~2^-65 — N is
increased and the computation redone.)

Usage
-----
    python3 compute_mersenne_bits.py --max-k 21           # quick validation run
    python3 compute_mersenne_bits.py --max-k 31           # full run (2^31 bits)
    python3 compute_mersenne_bits.py --max-k 31 --save-bits results/e2_bits.bin

Requires: gmpy2 (install into scripts/.venv as documented in README.md)
"""

import argparse
import math
import sys
import time

try:
    from gmpy2 import mpz, popcount
except ImportError:
    sys.exit("gmpy2 is required: pip install gmpy2 (or use scripts/.venv/bin/python)")

GUARD = 64          # guard bits below the lowest position we extract
LEAF = 256          # binary-splitting leaf size (small-int direct computation)

# Known values independently checked against the factorial series (k=1..20),
# used to validate the computation end-to-end.
KNOWN_BITS = {1: 1, 2: 1, 3: 1, 4: 0, 5: 1, 6: 1, 7: 1, 8: 1, 9: 0, 10: 1,
              11: 0, 12: 0, 13: 0, 14: 0, 15: 1, 16: 1, 17: 0, 18: 0, 19: 0, 20: 0}


def log2_fact(n):
    """log2(n!) via the log-gamma function."""
    return math.lgamma(n + 1) / math.log(2)


def find_min_N(q_bits, guard=GUARD):
    """Smallest N such that (N+1)! > 2^(q_bits + guard)."""
    target = q_bits + guard
    lo, hi = 2, 1
    while log2_fact(hi + 1) <= target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if log2_fact(mid + 1) > target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def split(a, b):
    """Binary splitting over [a, b].  Returns (P, Q) with
    Q = prod_{i=a}^b i and P = sum_{n=a}^b b!/n!  (exact integers)."""
    if b - a < LEAF:
        # direct computation: P = sum_{n=a}^b prod_{i=n+1}^b i, Q = prod_{i=a}^b i
        P = mpz(0)
        r = mpz(1)
        for n in range(b, a - 1, -1):
            P += r
            r *= n
        return P, r
    m = (a + b) // 2
    Pl, Ql = split(a, m)
    Pr, Qr = split(m + 1, b)
    return Pl * Qr + Pr, Ql * Qr


def trailing_ones(w):
    """Number of trailing 1-bits of w (w >= 0)."""
    # (w+1) & ~w is exactly the lowest zero bit of w, i.e. 2^t.
    return ((w + 1) & ~w).bit_length() - 1


def compute_W(q_bits, N):
    """W = floor(2^q_bits * A_N / N!) via binary splitting."""
    A, fact = split(2, N)
    return (A << q_bits) // fact


def factor_trial(n):
    """Factor n < 2^31 by trial division (sufficient for 2^k - 1, k <= 30)."""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def primitive_prime_divisors(k):
    """Primitive prime divisors of 2^k - 1: primes p | 2^k-1 with ord_p(2) = k
    (Zsigmondy: they exist for all k > 1, k != 6)."""
    n = (1 << k) - 1
    prims = []
    for p in factor_trial(n):
        # ord_p(2) = k iff 2^k == 1 (mod p) and 2^d != 1 for all proper d | k
        if pow(2, k, p) != 1:
            continue
        ok = True
        d = 1
        while d * d <= k:
            if k % d == 0:
                for e in (d, k // d):
                    if e < k and pow(2, e, p) == 1:
                        ok = False
            d += 1
        if ok:
            prims.append(p)
    return sorted(prims)


def self_test():
    """Validate the binary-splitting invariants on small inputs."""
    for N in (2, 3, 5, 10, 100, 1000):
        A, fact = split(2, N)
        direct_A = sum(math.factorial(N) // math.factorial(n) for n in range(2, N + 1))
        assert A == direct_A, f"A_{N} mismatch"
        assert fact == math.factorial(N), f"N! mismatch at N={N}"
    # combine-formula spot check against the direct definition
    for (a, b) in ((2, 7), (3, 9), (5, 5)):
        P, Q = split(a, b)
        direct_P = sum(math.factorial(b) // math.factorial(n) for n in range(a, b + 1))
        direct_Q = math.prod(range(a, b + 1))
        assert (P, Q) == (direct_P, direct_Q), f"split({a},{b}) mismatch"
    print("self-test passed: binary splitting matches direct definitions")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-k", type=int, default=30,
                    help="compute bits at positions 2^k - 1 for k = 1..max-k")
    ap.add_argument("--save-bits", type=str, default=None,
                    help="optional path to save the full bitstring (Q_bits bits)")
    ap.add_argument("--out", type=str, default=None, help="output results file")
    args = ap.parse_args()

    K = args.max_k
    q_bits = (1 << K) + GUARD
    print(f"target: bits of e-2 at Mersenne positions 2^k - 1, k = 1..{K}")
    print(f"fixed-point precision: Q_bits = 2^{K} + {GUARD} = {q_bits:,} bits "
          f"({q_bits / 8 / 1e6:.1f} MB)")

    self_test()

    N = find_min_N(q_bits)
    print(f"partial-sum cutoff: N = {N:,}  (log2((N+1)!) = {log2_fact(N + 1):,.0f} > "
          f"{q_bits + GUARD:,})")

    t0 = time.time()
    W = compute_W(q_bits, N)
    t1 = time.time()
    print(f"binary splitting + division: {t1 - t0:.1f}s "
          f"(W has {W.bit_length():,} bits)")

    t = trailing_ones(W)
    print(f"trailing ones of W: t = {t} (need t <= {GUARD} for rigor)")
    while t > GUARD:
        # astronomically unlikely; increase the cutoff and recompute
        N += 1000
        print(f"  t > GUARD: retrying with N = {N:,}")
        W = compute_W(q_bits, N)
        t = trailing_ones(W)

    # bit m of e-2 is bit (q_bits - m) of V in {W, W+1}; all our positions
    # m <= 2^K - 1 give q_bits - m >= GUARD + 1 > t, so bits of W are exact.
    def bit_at(m):
        return (W >> (q_bits - m)) & 1

    # validate against the known table (k <= 20)
    for k, expected in KNOWN_BITS.items():
        if k > K:
            break
        got = bit_at((1 << k) - 1)
        status = "OK" if got == expected else "MISMATCH"
        print(f"  validate k={k:2d}: bit(2^{k}-1) = {got} (expected {expected}) {status}")
        assert got == expected, f"validation failed at k={k}"

    # main results table
    rows = []
    n_ones = 0
    all_prims = set()
    for k in range(1, K + 1):
        m = (1 << k) - 1
        b = bit_at(m)
        prims = primitive_prime_divisors(k) if b == 1 and k > 1 else []
        if b == 1:
            n_ones += 1
            all_prims.update(prims)
        rows.append((k, m, b, prims))

    print(f"\n{'k':>3} {'position 2^k-1':>15} {'bit':>4}  primitive prime divisors")
    for k, m, b, prims in rows:
        print(f"{k:>3} {m:>15,} {b:>4}  {prims if prims else ''}")
    print(f"\n1-bits: {n_ones}/{K} ({100.0 * n_ones / K:.0f}%)")
    print(f"distinct primitive primes collected: {len(all_prims)}: {sorted(all_prims)}")

    # overall 1-bit density of the first 2^K bits (popcount of W's top bits)
    top = W >> GUARD  # the first 2^K bits of e-2
    dens = popcount(top) / (1 << K)
    print(f"1-bit density among first 2^{K} positions: {dens:.6f}")

    if args.save_bits:
        nbytes = (q_bits + 7) // 8
        with open(args.save_bits, "wb") as f:
            f.write(int(W).to_bytes(nbytes, "big"))
        print(f"saved full {q_bits:,}-bit fixed-point value to {args.save_bits}")

    if args.out:
        with open(args.out, "w") as f:
            f.write(f"# Mersenne-position bits of e-2, k=1..{K}, Q_bits={q_bits}, N={N}\n")
            f.write("# k position bit primitive_primes\n")
            for k, m, b, prims in rows:
                f.write(f"{k} {m} {b} {' '.join(map(str, prims))}\n".rstrip() + "\n")
        print(f"wrote results to {args.out}")


if __name__ == "__main__":
    main()
