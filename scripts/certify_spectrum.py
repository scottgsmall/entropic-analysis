#!/usr/bin/env python3
"""Certify prime-spectrum membership for e-2 and pi-3 from bit files.

For each prime p, find the smallest witness m = k*p <= nbits with bit_m = 1.
By the bridge lemma (mem_realToInfiniteNatSet_iff_bitR_of_irrational), bit_m = 1
implies m in natSet(x), so p | m implies p in primeSpectrumOfReal(x).

Also reports: max one-run length, and |S ∩ [1,X]| at X = 2^k.

Usage: scripts/.venv/bin/python scripts/certify_spectrum.py
"""
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"


def load_bits(path):
    raw = np.fromfile(path, dtype=np.uint8)
    return np.unpackbits(raw)


def primes_upto(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return np.nonzero(sieve)[0]


def max_one_run(bits):
    d = np.diff(np.concatenate(([0], bits.astype(np.int8), [0])))
    starts = np.nonzero(d == 1)[0]
    ends = np.nonzero(d == -1)[0]
    if len(starts) == 0:
        return 0, None
    lengths = ends - starts
    i = int(np.argmax(lengths))
    return int(lengths[i]), (int(starts[i]) + 1, int(ends[i]))  # 1-indexed positions


def certify(bits, name, out_path, witness_bound):
    n = len(bits)
    k = n.bit_length() - 1
    lines = [f"=== {name}: {n} bits (2^{k}; 64 guard bits removed) ===", ""]
    # max one-run
    mr, pos = max_one_run(bits)
    lines.append(f"max one-run length: {mr} at positions {pos}")
    lines.append(f"  -> certifies all primes <= {mr} in spectrum (run theorem)")
    # bit counts at powers of 2
    cs = np.cumsum(bits, dtype=np.int64)
    counts = []
    k = 10
    while (1 << k) <= n:
        counts.append((k, int(cs[(1 << k) - 1])))
        k += 10
    lines.append("1-bit counts |S ∩ [1,2^k]|: " + ", ".join(f"2^{k}:{c}" for k, c in counts))
    lines.append("")
    # witnesses per prime
    primes = primes_upto(min(n, 5_000_000))
    witnesses = {}
    first_failure = None
    for p in primes:
        p = int(p)
        if p > n:
            break
        seg = bits[p - 1 :: p]  # bits at positions p, 2p, 3p, ...
        idx = np.nonzero(seg)[0]
        if len(idx) == 0:
            if first_failure is None:
                first_failure = p
            lines.append(f"p={p}: NO WITNESS <= {n}")
            continue
        m = int(idx[0] + 1) * p
        witnesses[p] = m
    # Largest P such that every prime <= P has a witness.
    P = 0
    prime_set = set(int(p) for p in primes)
    for p in sorted(prime_set):
        if p in witnesses:
            P = p
        else:
            break
    lines.append(f"primes with witnesses: {len(witnesses)} (largest prime with witness: {max(witnesses) if witnesses else None})")
    lines.append(f"largest P such that ALL primes <= P are certified: {P}")
    lines.append(f"first prime without witness: {first_failure}")
    lines.append("")
    # witnesses within Lean-verifiable bound
    within = {p: m for p, m in witnesses.items() if m <= witness_bound}
    lines.append(f"witnesses with m <= {witness_bound} (Lean-verifiable range): {len(within)} primes")
    missing_small = [p for p in sorted(prime_set) if p <= witness_bound and p not in within]
    lines.append(f"primes <= {witness_bound} WITHOUT small witness: {missing_small}")
    lines.append("")
    lines.append("witness table (p: m) for p <= 200:")
    lines.append(", ".join(f"{p}:{witnesses[p]}" for p in sorted(witnesses) if p <= 200))
    out_path.write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:12]))
    print(f"... written to {out_path}")
    return witnesses


def main():
    guard_bits = 64
    e2 = load_bits(RESULTS / "e2_bits_2pow31.bin")[:-guard_bits]
    pi = load_bits(RESULTS / "pi_bits_2pow30.bin")[:-guard_bits]
    # Lean-verifiable bounds: e-2 via series approximant n=30 -> m <= ~110;
    # pi-3 via mathlib pi_gt_d20/pi_lt_d20 -> m <= ~66
    certify(e2, "e-2", RESULTS / "spectrum_certification_e2.txt", witness_bound=110)
    print()
    certify(pi, "pi-3", RESULTS / "spectrum_certification_pi.txt", witness_bound=66)


if __name__ == "__main__":
    main()
