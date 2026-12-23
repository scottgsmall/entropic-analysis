#!/usr/bin/env python3
"""Unit tests for scripts/verify_independent_prefixes.py.

Covers the directed-rounding helper logic on small cases:
  * the nested-floor identity used for the prefix comparison,
  * outward rounding on the NEGATIVE Machin term (with a concrete
    counterexample showing the naive same-side variant is invalid),
  * MPFR directed enclosures of e-2 (exp) and pi-3 (classic Machin)
    against exact rational references,
  * exact integer conversion of endpoints after enclosure,
  * claimed-prefix byte reading on synthetic dyadic files,
  * end-to-end PASS / FAIL / prefix-scope behaviour on synthetic files.

Run:  scripts/.venv/bin/python scripts/test_verify_independent_prefixes.py
"""

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import gmpy2
from gmpy2 import mpfr, mpq, mpz

import verify_independent_prefixes as vip


# ---------------------------------------------------------------------------
# Exact rational references (independent of MPFR floating point)
# ---------------------------------------------------------------------------

def exact_e2_bracket(terms):
    """e-2 = sum_{n>=2} 1/n! lies in [S, S + 2/(terms+1)!] where S is the
    partial sum through n = terms (tail < 2/(terms+1)!)."""
    S = mpq(0)
    term = mpq(1, 2)
    for n in range(2, terms + 1):
        if n > 2:
            term = term / n
        S += term
    tail = mpq(2, 1)
    for n in range(2, terms + 2):
        tail = tail / n
    return S, S + tail


def exact_atan_inv_bracket(q, K):
    """atan(1/q) = sum_{k>=0} (-1)^k / ((2k+1) q^(2k+1)) is alternating with
    strictly decreasing terms, so the truth lies between the partial sums
    S_K and S_{K+1}.  Returns (lo, hi) exact mpq."""
    def partial(K_end):
        s = mpq(0)
        q2 = q * q
        qpow = mpq(q)          # q^(2k+1), k = 0 first
        for k in range(K_end + 1):
            s += mpq((-1) ** k, (2 * k + 1)) / qpow
            qpow *= q2
        return s
    a, b = partial(K), partial(K + 1)
    return (a, b) if a <= b else (b, a)


def exact_pi3_bracket(K):
    """pi-3 via classic Machin with exact rational alternating-series
    brackets: pi/4 = 4*atan(1/5) - atan(1/239)."""
    lo5, hi5 = exact_atan_inv_bracket(5, K)
    lo239, hi239 = exact_atan_inv_bracket(239, K)
    pi4_lo = 4 * lo5 - hi239     # negative term: subtract the UPPER end
    pi4_hi = 4 * hi5 - lo239
    return 4 * pi4_lo - 3, 4 * pi4_hi - 3


def exact_floor_scaled(bracket, Q):
    """floor(2^Q * x) for x in bracket, requiring the bracket to pin it.
    Uses vip.floor_mpq (exact mpz division), NOT gmpy2.floor on mpq -- see
    TestGmpy2FloorBug."""
    lo, hi = bracket
    a = vip.floor_mpq(lo * (mpz(1) << Q))
    b = vip.floor_mpq(hi * (mpz(1) << Q))
    if a != b:
        raise ValueError("bracket too wide to pin the floor; increase terms")
    return a


def write_claimed_file(path, W, Q_file):
    """Write W = floor(2^Q_file * x) as a big-endian Q_file-bit window."""
    nbytes = (Q_file + 7) // 8
    with open(path, "wb") as f:
        f.write(int(W).to_bytes(nbytes, "big"))


def flip_bit(path, position):
    """Flip bit `position` (1-indexed from the start of the stream)."""
    with open(path, "rb") as f:
        data = bytearray(f.read())
    idx = (position - 1) // 8
    data[idx] ^= 1 << (7 - (position - 1) % 8)
    with open(path, "wb") as f:
        f.write(bytes(data))


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------

class TestNestedFloor(unittest.TestCase):
    def test_identity_random_rationals(self):
        """floor(floor(y)/2^g) == floor(y/2^g) for exact rational y >= 0,
        cross-checked against pure Python integer arithmetic."""
        import random
        rng = random.Random(12345)
        for _ in range(200):
            n, d = rng.randrange(0, 10 ** 6), rng.randrange(1, 10 ** 6)
            y = mpq(n, d)
            for g in (0, 1, 2, 7, 64):
                # floor(floor(y)/2^g): floor(y) is an integer, so this is a shift
                lhs = vip.nested_floor_shift(vip.floor_mpq(y), g)
                rhs = vip.floor_mpq(y / (mpz(1) << g))
                self.assertEqual(lhs, rhs)
                # pure-Python cross-check: n//(d<<g) == (n//d)>>g
                self.assertEqual(int(lhs), (n // d) >> g)
                self.assertEqual(int(rhs), n // (d << g))

    def test_helper_matches_identity(self):
        """nested_floor_shift(floor(2^(N+g) x), g) == floor(2^N x)."""
        lo, hi = exact_e2_bracket(60)
        N, g = 40, 64
        mid = (lo + hi) / 2
        A = vip.floor_mpq(mid * (mpz(1) << (N + g)))
        self.assertEqual(vip.nested_floor_shift(A, g),
                         vip.floor_mpq(mid * (mpz(1) << N)))

    def test_floor_mpq_against_python_ints_at_scale(self):
        """floor_mpq must agree with Python ints on ~2^20-bit values (the
        scale of the real run)."""
        import random
        rng = random.Random(999)
        for _ in range(3):
            n = rng.randrange(1 << 1048575, 1 << 1048576)
            d = rng.randrange(1 << 200, 1 << 201) | 1
            q = mpq(n, d) * (mpz(1) << 1000)
            self.assertEqual(int(vip.floor_mpq(q)),
                             (n << 1000) // d)


class TestGmpy2FloorBug(unittest.TestCase):
    """Regression tests for exact large-mpq flooring.

    gmpy2 2.3.2 fails the recorded counterexample, but fixed versions may not.
    These tests assert our helper's correctness rather than requiring an
    external library bug to remain present."""

    def test_large_counterexample_exact_helper(self):
        N, D = 752835676596114960461821107290096077, 4194304
        q = mpq(N, D)
        # gmpy2 2.3.2 gets this wrong; fixed versions may get it right. Our
        # exact helper must be correct on both, so do not assert an external bug.
        self.assertEqual(int(vip.floor_mpq(q)), N // D)
        self.assertTrue(mpq(0) <= q - vip.floor_mpq(q) < 1)

    def test_random_large_exact_helper(self):
        import random
        rng = random.Random(7)
        for _ in range(20):
            n = rng.randrange(1 << 127, 1 << 128)
            d = 1 << 22
            self.assertEqual(int(vip.floor_mpq(mpq(n, d))), n // d)


class TestOutwardSub(unittest.TestCase):
    def test_negative_term_rounded_outward(self):
        """pos - neg with pos = 1 exact, neg in [3/8, 5/8] (dyadic, exact):
        the helper's lower endpoint must use neg_hi = 5/8."""
        prec = 64
        ctx_rd, ctx_ru = vip.directed_contexts(prec)
        one = mpfr(1)
        neg_lo, neg_hi = mpfr(3) / 8, mpfr(5) / 8   # exact dyadics
        lo, hi = vip.outward_sub(ctx_rd, ctx_ru, one, one, neg_lo, neg_hi)
        for neg in (mpq(3, 8), mpq(1, 2), mpq(5, 8)):
            truth = 1 - neg
            self.assertLessEqual(mpq(lo), truth)
            self.assertGreaterEqual(mpq(hi), truth)
        # the naive same-side variant (neg_lo in the lower endpoint) is
        # INVALID: 1 - 3/8 = 5/8 > 1 - 5/8 = 3/8 = truth at neg = 5/8
        naive_lo = ctx_rd.sub(one, neg_lo)
        self.assertGreater(mpq(naive_lo), 1 - mpq(5, 8))


class TestEnclosures(unittest.TestCase):
    def test_e2_enclosure_contains_exact_reference(self):
        for prec in (64, 256, 1024):
            x_lo, x_hi = vip.enclose_e_minus_2(prec)
            lo, hi = exact_e2_bracket(80)   # bracket width ~ 2^-350
            self.assertLessEqual(mpq(x_lo), hi)
            self.assertGreaterEqual(mpq(x_hi), lo)
            self.assertLessEqual(x_lo, x_hi)
            # enclosure is tight: a few ulps at `prec`
            self.assertLess(vip.enclosure_width_ulps(x_lo, x_hi, prec), 8.0)

    def test_pi3_machin_enclosure_contains_exact_reference(self):
        for prec in (64, 256, 1024):
            x_lo, x_hi = vip.enclose_pi_minus_3(prec)
            lo, hi = exact_pi3_bracket(60)  # bracket width ~ 2^-270
            self.assertLessEqual(mpq(x_lo), hi)
            self.assertGreaterEqual(mpq(x_hi), lo)
            self.assertLessEqual(x_lo, x_hi)
            self.assertLess(vip.enclosure_width_ulps(x_lo, x_hi, prec), 8.0)

    def test_classic_machin_not_hwang(self):
        """The pi-3 enclosure must use classic Machin 4*atan(1/5)-atan(1/239),
        not the Hwang Chien-Lih formula used by compute_pi_bits.py."""
        self.assertEqual(vip.MACHIN_TERMS, ((4, 5), (-1, 239)))

    def test_enclosure_monotone_in_precision(self):
        """A higher-precision enclosure must refine (be contained in) a
        lower-precision one -- plumbing check on the directed chains."""
        lo64, hi64 = vip.enclose_e_minus_2(64)
        lo256, hi256 = vip.enclose_e_minus_2(256)
        self.assertLessEqual(mpq(lo64), mpq(lo256))
        self.assertGreaterEqual(mpq(hi64), mpq(hi256))
        lo64, hi64 = vip.enclose_pi_minus_3(64)
        lo256, hi256 = vip.enclose_pi_minus_3(256)
        self.assertLessEqual(mpq(lo64), mpq(lo256))
        self.assertGreaterEqual(mpq(hi64), mpq(hi256))


class TestEndpointIntegerConversion(unittest.TestCase):
    def test_conversion_after_enclosure(self):
        """A = floor(2^Q x_lo) <= floor(2^Q x) <= B = floor(2^Q x_hi),
        with the true floor taken from an exact rational bracket."""
        prec, Q = 256, 200
        x_lo, x_hi = vip.enclose_e_minus_2(prec)
        A, B = vip.endpoints_to_scaled_integers(x_lo, x_hi, Q)
        self.assertLessEqual(A, B)
        true_floor = exact_floor_scaled(exact_e2_bracket(80), Q)
        self.assertLessEqual(A, true_floor)
        self.assertLessEqual(true_floor, B)
        self.assertLessEqual(int(B - A), 2)   # tight at prec = Q + 56

    def test_conversion_is_exact_rational(self):
        """mpq(mpfr) conversion must be exact: floor(2^Q * endpoint) computed
        via mpq equals the mpfr value scaled exactly."""
        prec, Q = 128, 100
        x_lo, _ = vip.enclose_pi_minus_3(prec)
        A, _ = vip.endpoints_to_scaled_integers(x_lo, x_lo, Q)
        # exact check: A <= 2^Q * x_lo < A + 1 as rationals
        self.assertLessEqual(mpq(A), mpq(x_lo) * (mpz(1) << Q))
        self.assertLess(mpq(x_lo) * (mpz(1) << Q), mpq(A + 1))


class TestReadClaimedPrefix(unittest.TestCase):
    def test_dyadic_files(self):
        """Synthetic files with known dyadic x: prefix must equal
        floor(2^N * x) including leading zeros."""
        with tempfile.TemporaryDirectory() as d:
            # x = 5/8 = 0.101 binary, Q_file = 16 -> W = floor(2^16 * 5/8)
            p = os.path.join(d, "a.bin")
            write_claimed_file(p, (mpz(1) << 16) * 5 // 8, 16)
            P, Q_file, size, head = vip.read_claimed_prefix(p, 8)
            self.assertEqual((Q_file, size), (16, 2))
            self.assertEqual(P, 0b10100000)          # floor(2^8 * 5/8) = 160
            P, _, _, _ = vip.read_claimed_prefix(p, 12)
            self.assertEqual(P, 0b101000000000)       # floor(2^12 * 5/8)
            P, _, _, _ = vip.read_claimed_prefix(p, 16)
            self.assertEqual(P, (mpz(1) << 16) * 5 // 8)
            # x = 1/16 = 0.0001 binary: leading zeros must be preserved
            p2 = os.path.join(d, "b.bin")
            write_claimed_file(p2, (mpz(1) << 16) // 16, 16)
            P, _, _, _ = vip.read_claimed_prefix(p2, 4)
            self.assertEqual(P, 0b0001)               # floor(2^4 / 16) = 1
            P, _, _, _ = vip.read_claimed_prefix(p2, 8)
            self.assertEqual(P, 0b00010000)           # floor(2^8 / 16) = 16

    def test_reads_only_head(self):
        """A file much larger than N must still verify from its head only."""
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "big.bin")
            Q_file = 4096
            W = exact_floor_scaled(exact_e2_bracket(600), Q_file)
            write_claimed_file(p, W, Q_file)
            P, Qf, size, head = vip.read_claimed_prefix(p, 64)
            self.assertEqual(Qf, Q_file)
            self.assertEqual(len(head), 8)
            self.assertEqual(P, W >> (Q_file - 64))


class TestVerifyPrefixEndToEnd(unittest.TestCase):
    """End-to-end on synthetic claimed files built from exact rational
    references (independent of MPFR)."""

    def _synthetic(self, d, name, bracket_fn, Q_file):
        p = os.path.join(d, name)
        W = exact_floor_scaled(bracket_fn(), Q_file)
        write_claimed_file(p, W, Q_file)
        return p, W

    def test_e2_pass(self):
        with tempfile.TemporaryDirectory() as d:
            p, W = self._synthetic(d, "e2.bin", lambda: exact_e2_bracket(120), 512)
            r = vip.verify_prefix("synthetic e-2", p, vip.enclose_e_minus_2,
                                 N=64, guard=64, slack=32)
            self.assertEqual(r["verdict"], "PASS")
            self.assertTrue(r["pinned"])
            self.assertEqual(r["P"], W >> (512 - 64))

    def test_pi3_pass(self):
        with tempfile.TemporaryDirectory() as d:
            p, W = self._synthetic(d, "pi.bin", lambda: exact_pi3_bracket(200), 512)
            r = vip.verify_prefix("synthetic pi-3", p, vip.enclose_pi_minus_3,
                                 N=64, guard=64, slack=32)
            self.assertEqual(r["verdict"], "PASS")
            self.assertTrue(r["pinned"])
            self.assertEqual(r["P"], W >> (512 - 64))

    def test_corruption_inside_prefix_fails(self):
        with tempfile.TemporaryDirectory() as d:
            p, W = self._synthetic(d, "e2.bin", lambda: exact_e2_bracket(120), 512)
            flip_bit(p, 10)                    # within the first N=64 bits
            r = vip.verify_prefix("corrupted", p, vip.enclose_e_minus_2,
                                 N=64, guard=64, slack=32)
            self.assertEqual(r["verdict"], "FAIL")

    def test_corruption_beyond_prefix_still_passes(self):
        """Documents the scope honestly: this is a PREFIX check.  Flipping a
        bit at position 100 (> N=64, < Q_file=512) must NOT be detected."""
        with tempfile.TemporaryDirectory() as d:
            p, W = self._synthetic(d, "e2.bin", lambda: exact_e2_bracket(120), 512)
            flip_bit(p, 100)
            r = vip.verify_prefix("corrupted-tail", p, vip.enclose_e_minus_2,
                                 N=64, guard=64, slack=32)
            self.assertEqual(r["verdict"], "PASS")

    def test_n_exceeding_file_is_error(self):
        with tempfile.TemporaryDirectory() as d:
            p, W = self._synthetic(d, "e2.bin", lambda: exact_e2_bracket(120), 512)
            r = vip.verify_prefix("too-big", p, vip.enclose_e_minus_2,
                                 N=1024, guard=64, slack=32)
            self.assertEqual(r["verdict"], "ERROR")
            self.assertIn("exceeds", r["error"])

    def test_missing_file_is_error(self):
        r = vip.verify_prefix("missing", "/nonexistent/path.bin",
                              vip.enclose_e_minus_2, N=64, guard=64, slack=32)
        self.assertEqual(r["verdict"], "ERROR")


class TestFailClosedMain(unittest.TestCase):
    """Regression tests for every non-prefix condition that must fail the run."""

    def _result(self, label, N, *, legacy=False, q_adjust=0, bit=1):
        name = "e2_bits_2pow30.bin" if legacy else "e2_bits_2pow31.bin"
        expected_k = 30 if legacy else 31
        Q_file = (1 << expected_k) + 64 + q_adjust
        return {
            "label": label, "path": "/invalid/" + name, "verdict": "PASS",
            "N": N, "size": Q_file // 8, "Q_file": Q_file, "P": bit,
            "head": bit.to_bytes((N + 7) // 8, "big"),
            "prec": N + 96, "width_ulps": 0.0, "int_width": 0,
            "lo_pref": bit, "hi_pref": bit, "pinned": True,
            "guard": 64, "runtime": 0.0,
        }

    def _run_main(self, argv, *, q_adjust=0, differ=False, test_returncode=0):
        with tempfile.TemporaryDirectory() as d:
            out = os.path.join(d, "report.txt")
            def fake_verify(label, path, fn, N, guard, slack):
                legacy = "legacy" in label
                bit = 2 if differ and not legacy else 1
                return self._result(label, N, legacy=legacy,
                                    q_adjust=q_adjust, bit=bit)
            failed_tests = mock.Mock(returncode=test_returncode,
                                     stderr="mock test failure", stdout="")
            with mock.patch.object(vip, "verify_prefix", side_effect=fake_verify), \
                 mock.patch.object(vip.subprocess, "run", return_value=failed_tests), \
                 contextlib.redirect_stdout(io.StringIO()), \
                 contextlib.redirect_stderr(io.StringIO()):
                returncode = vip.main(argv + ["--out", out])
            with open(out) as f:
                report = f.read()
            return returncode, report, d

    def test_layout_mismatch_exits_nonzero(self):
        rc, report, _ = self._run_main(
            ["--max-bit", "6", "--pi-2pow30", "skip"], q_adjust=8)
        self.assertEqual(rc, 1)
        self.assertIn("MISMATCH", report)
        self.assertIn("overall verdict: FAIL", report)

    def test_cross_file_differ_exits_nonzero(self):
        rc, report, _ = self._run_main(
            ["--max-bit", "6", "--e2-2pow30", "legacy", "--pi-2pow30", "skip"],
            differ=True)
        self.assertEqual(rc, 1)
        self.assertIn("DIFFER", report)
        self.assertIn("cross-file prefix mismatch", report)

    def test_helper_test_failure_exits_nonzero_and_command_is_sanitized(self):
        rc, report, private_dir = self._run_main(
            ["--max-bit", "6", "--e2-2pow31", "/invalid/input.bin",
             "--pi-2pow30", "skip", "--with-tests"], test_returncode=1)
        self.assertEqual(rc, 1)
        self.assertIn("helper unit tests failed", report)
        command = next(line for line in report.splitlines() if line.startswith("command:"))
        self.assertIn("--with-tests", command)
        self.assertIn("input.bin", command)
        self.assertNotIn("/invalid", report)
        self.assertNotIn(private_dir, report)

    def test_error_report_omits_absolute_input_path(self):
        with tempfile.TemporaryDirectory() as d:
            missing = os.path.join(d, "missing.bin")
            out = os.path.join(d, "error-report.txt")
            with contextlib.redirect_stdout(io.StringIO()), \
                 contextlib.redirect_stderr(io.StringIO()):
                rc = vip.main(["--max-bit", "6", "--e2-2pow31", missing,
                               "--pi-2pow30", "skip", "--out", out])
            with open(out) as f:
                report = f.read()
            self.assertEqual(rc, 1)
            self.assertIn("overall verdict: FAIL", report)
            self.assertIn("missing.bin", report)
            self.assertNotIn(missing, report)
            self.assertNotIn(d, report)

    def test_no_targets_exits_nonzero(self):
        rc, report, _ = self._run_main(
            ["--max-bit", "6", "--e2-2pow31", "skip", "--pi-2pow30", "skip"])
        self.assertEqual(rc, 1)
        self.assertIn("no files were checked", report)


class TestParameterValidation(unittest.TestCase):
    def test_guard_minimum(self):
        """The task requires >= 64 guard bits; main() must reject less."""
        import subprocess
        script = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "verify_independent_prefixes.py")
        proc = subprocess.run([sys.executable, script, "--guard", "32"],
                              capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("guard", proc.stderr.lower())

    def test_max_bit_range(self):
        import subprocess
        script = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "verify_independent_prefixes.py")
        proc = subprocess.run([sys.executable, script, "--max-bit", "0"],
                              capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        proc = subprocess.run([sys.executable, script, "--max-bit", "99"],
                              capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
