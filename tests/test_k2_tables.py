"""Integer-only certificates for the checked-in production K2 tables.

The fixed constants are the authoritative law; no research dependency,
floating-point approximation, or external generated test vectors are needed.
"""
from math import isqrt
from pathlib import Path
import re

S = 1 << 200
ROOT = Path(__file__).resolve().parents[1]


def ceil_div(x, y):
    return (x + y - 1) // y


def roots():
    # Enclose 2^(-1/2^i) in units of 2^-200 using outward square roots.
    values = [(S // 2, S // 2)]
    for _ in range(48):
        lo, hi = values[-1]
        lower = isqrt(lo * S)
        upper = isqrt(hi * S)
        values.append((lower, upper + (upper * upper < hi * S)))
    return values


ROOTS = roots()


def exp2_bounds(numerator, bits):
    integer, fraction = divmod(numerator, 1 << bits)
    lo = hi = S
    for i in range(1, bits + 1):
        if fraction & (1 << (bits - i)):
            a, b = ROOTS[i]
            lo = lo * a // S
            hi = ceil_div(hi * b, S)
    return lo >> integer, ceil_div(hi, 1 << integer)


def threshold(k, m, chunks):
    # Independent arbitrary-precision implementation of the finite law.
    x = ceil_div(2 * k * m * (1 << 60) + m * m, 1 << 72)
    n, r = divmod(x, 1 << 48)
    e = 1 << 63
    for t in range(12):
        digit = (r >> (44 - 4 * t)) & 15
        if digit:
            e = (e * chunks[16 * t + digit]) >> 64
    return n, e


def test_k2_tables():
    header = (ROOT / "native/detail/k2_tables.h").read_text()
    chunks = [int(x, 16) for x in re.findall(r"0x([0-9a-f]{16})ull", header)]
    rows = [int(x, 16) for x in re.findall(r"0x([0-9a-f]{8})u\b", header)]
    assert len(chunks) == 12 * 16
    assert len(rows) == 4 * 256
    unit = S >> 64
    for t in range(12):
        assert chunks[16 * t] == 0
        for d in range(1, 16):
            lo, hi = exp2_bounds(d, 4 * (t + 1))
            c = chunks[16 * t + d]
            # C is at most the exact floor, and at worst one below it.
            assert c * unit <= lo and hi < (c + 2) * unit

    for k in range(4):
        for j in range(256):
            row = rows[256 * k + j]
            a, r = row & 65535, (row >> 16) + 1
            # Direct soundness obligations: no regeneration equality
            # or monotonicity of the computed threshold is needed.
            lo, _ = exp2_bounds(2 * k * (j + 1) * 256 + (j + 1)**2, 16)
            _, hi = exp2_bounds(2 * k * j * 256 + j*j, 16)
            assert a * S**2 <= (1 << 16) * lo * (S - (S >> 45))
            assert r * S >= (1 << 16) * hi
            # Certify the actual finite law at both extremes, using
            # monotonicity proved in docs/K2-LAW.md.
            n_lo, e_lo = threshold(k, (j << 52) + 1, chunks)
            n_hi, e_hi = threshold(k, (j + 1) << 52, chunks)
            assert a << (n_hi + 47) <= e_hi
            assert r << (n_lo + 47) >= e_lo
            assert 0 <= a <= r <= 65536

    # Certified accept cells for shells 0, 1, 2 give a rational lower
    # bound on complete-proposal success; the other shells only add mass.
    totals = [sum(row & 65535 for row in rows[256*k:256*(k+1)])
              for k in range(3)]
    assert totals == [13573449, 7846954, 5145695]
    numerator = 16 * totals[0] + 8 * totals[1] + totals[2]
    denominator = 1 << 29
    assert numerator == 285096511
    assert 1000 * numerator >= 531 * denominator
    assert 10**21 * (denominator - numerator)**64 <= denominator**64


if __name__ == "__main__":
    test_k2_tables()
    print("K2: 180 factors, 1024 filter rows, rational failure bound passed")
