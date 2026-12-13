"""Exact last starts for disjoint equal sums of three cubes, width >= 136.

Only uses the Python standard library. Run 'python frontier.py 137 138 139'.
"""

from argparse import ArgumentParser
from math import isqrt
from typing import NamedTuple


class Witness(NamedTuple):
    start: int
    width: int  # actual span, possibly less than the permitted width
    left: tuple
    right: tuple


def divisors(n):
    """Positive divisors of a nonzero integer."""
    n = abs(n)
    if not n:
        raise ValueError("zero has infinitely many divisors")
    for e in range(1, isqrt(n) + 1):
        if n % e == 0:
            yield e
            if e * e != n:
                yield n // e


def candidates(width):
    """All tests above the baseline, plus an attaining baseline witness."""
    if width < 136:
        raise ValueError("the proof requires width >= 136")
    m, j = divmod(width, 4)
    base = 2*m**3 - 3*m
    yield Witness(base, 4*m, (0, 3*m-1, 3*m+1), (m, m, 4*m))
    for offset, ks in enumerate([(-1, 1), (-2, 2), (-3, -1, 1, 3)][:j], 1):
        h = 4*m + offset
        for k in ks:
            s = (h + k) // 2
            n = h*k - 4
            for e in divisors(n):
                d = n // e
                if (e - d) % 2:
                    continue
                u, v = (e - d) // 2, (e + d) // 2
                if (s - v) % 2 or (s + h - u) % 2:
                    continue
                r, t = (s - v) // 2, (s + v) // 2
                p, q = (s + h - u) // 2, (s + h + u) // 2
                if not 0 < r <= t < p <= q < h:
                    continue
                b2 = h*r*t - h - s
                if b2 % 2 or b2 <= 2*base:
                    continue
                yield Witness(b2 // 2, h, (0, p, q), (r, t, h))


def verify(width, w):
    """Directly check the actual integers, independently of the test equations."""
    b, h, x, y = w
    return (min(x + y) == 0 and max(x + y) == h <= width
            and set(x).isdisjoint(y)
            and sum((b+a)**3 for a in x) == sum((b+a)**3 for a in y))


def largest(width):
    return max(candidates(width))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("widths", type=int, nargs="+")
    for width in parser.parse_args().widths:
        w = largest(width)
        if not verify(width, w):
            raise ArithmeticError(w)
        print(width, w)
