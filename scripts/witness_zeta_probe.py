#!/usr/bin/env python3
"""Probe the witness zeta function G_x(s) and the bit power series B_x(z).

1. Residue/density probe: G_x(s) = sum_{p witnessed} p^{-s} vs P(s) = sum_{all primes}
   p^{-s} for real s -> 1+.  If the witnessed primes have a density delta, the ratio
   G_x(s)/P(s) -> delta as s -> 1+ (both diverge like delta*log(1/(s-1))).  This delta
   is the "residue coefficient" the residue theorem would extract.
2. Complex-s probe: |G_x(s)|/|P(s)| for s = 1.05 + it — oscillation would signal
   natural-boundary behavior.
3. Polya-Carlson probe: B_x(z) = sum bit_m(x) z^m at z = r*e^{i*theta}, r -> 1.
   Rational x (control: x = 1/3, period-2 bits) gives poles at roots of unity;
   irrational x (e-2) should show natural-boundary behavior (wild growth).

Usage: scripts/.venv/bin/python scripts/witness_zeta_probe.py
"""
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"


def load_bits(path):
    return np.unpackbits(np.fromfile(path, dtype=np.uint8))


def primes_upto(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return np.nonzero(sieve)[0]


def first_witnesses(bits, max_prime):
    n = len(bits)
    fw = {}
    for p in primes_upto(min(max_prime, n)):
        p = int(p)
        seg = bits[p - 1 :: p]
        idx = np.nonzero(seg)[0]
        if len(idx):
            fw[p] = int(idx[0] + 1) * p
    return fw


def main():
    lines = []
    MAXP = 2_000_000
    all_primes = primes_upto(MAXP).astype(np.float64)

    for name, fname in [("e-2", "e2_bits_2pow31.bin"), ("pi-3", "pi_bits_2pow30.bin")]:
        bits = load_bits(RESULTS / fname)[:-64]
        fw = first_witnesses(bits, MAXP)
        witnessed = np.array(sorted(fw.keys()), dtype=np.float64)
        lines.append(f"=== {name}: {len(witnessed)} witnessed primes <= {MAXP} ===")
        lines.append("s, G_x(s), P(s), ratio G/P:")
        for s in [3.0, 2.0, 1.5, 1.2, 1.1, 1.05, 1.02, 1.01, 1.005]:
            G = float(np.sum(witnessed ** (-s)))
            P = float(np.sum(all_primes ** (-s)))
            lines.append(f"  s={s:<6}: G={G:.6f}  P={P:.6f}  ratio={G/P:.4f}")
        # complex-s probe
        lines.append("complex s = 1.05 + it: |G|/|P|:")
        for t in [0.0, 5.0, 20.0, 100.0]:
            s = 1.05 + 1j * t
            G = np.sum(witnessed ** (-s))
            P = np.sum(all_primes ** (-s))
            lines.append(f"  t={t:<6}: |G|={abs(G):.6f}  |P|={abs(P):.6f}  ratio={abs(G)/abs(P):.4f}")
        lines.append("")

    # Polya-Carlson probe: bit power series near |z| = 1
    lines.append("=== Polya-Carlson probe: |B_x(r e^{i theta})|, M = 2^20 terms ===")
    M = 2 ** 20
    m = np.arange(1, M + 1)
    cases = [("e-2 (irrational)", load_bits(RESULTS / "e2_bits_2pow31.bin")[:M]),
             ("1/3 (rational, period 2)", None)]
    # rational control: x = 1/3 = 0.010101..._2 -> bits at even positions
    ctrl = np.zeros(M, dtype=np.uint8)
    ctrl[1::2] = 1  # positions 2,4,6,... (1-indexed) -> index 1,3,5,...
    cases[1] = ("1/3 (rational, period 2)", ctrl)
    thetas = [0.0, np.pi / 7, np.pi / 3, np.pi / 2, 2 * np.pi / 3, np.pi]
    for label, bits in cases:
        lines.append(f"-- {label} --")
        b = bits.astype(np.float64)
        for r in [0.9, 0.99, 0.999]:
            row = []
            for th in thetas:
                z = r * np.exp(1j * th)
                # B(z) = sum_m bit_m z^m ; compute via Horner from the top for stability
                # use direct power sum (M = 2^20 is fine)
                B = np.sum(b * z ** m)
                row.append(f"theta={th:.2f}:|B|={abs(B):.3e}")
            lines.append(f"  r={r}: " + "  ".join(row))
        lines.append("")
    out = RESULTS / "witness_zeta_probe.txt"
    out.write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(f"written to {out}")


if __name__ == "__main__":
    main()
