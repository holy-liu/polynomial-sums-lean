"""Independent enumeration for checking frontier.py. No third-party dependencies."""

from collections import defaultdict
from itertools import combinations_with_replacement, permutations
from math import isqrt

from frontier import Witness, candidates, largest, verify


def enumerate_above(limit):
    """Match ordinary sums and solve for the start using the cube expansion.

    At the tested widths every start above the baseline exceeds 4*width**2,
    so the ordinary sums must agree. Orient by the minimum. Do not assume
    which side has the maximum, the square defect, or the eight slots.
    """
    triples = defaultdict(list)
    for r, t, c in combinations_with_replacement(range(1, limit+1), 3):
        triples[r+t+c].append((r, t, c, r*r+t*t+c*c, r**3+t**3+c**3))
    found = set()
    for p, q in combinations_with_replacement(range(limit+1), 2):
        sq, cu = p*p+q*q, p**3+q**3
        for r, t, c, sq2, cu2 in triples[p+q]:
            h = max(q, c)
            if h < 137 or p in (r, t, c) or q in (r, t, c):
                continue
            m = h // 4
            denom = 3*(sq-sq2)
            if denom == 0:
                if cu == cu2:
                    raise ArithmeticError((p, q, r, t, c))
                continue
            if (cu2-cu) % denom == 0:
                b = (cu2-cu) // denom
                if b > 2*m**3 - 3*m:
                    found.add(Witness(b, h, (0, p, q), (r, t, c)))
    return found


def direct_count(b, width):
    """Count via raw cube sums, without assuming any ordinary-sum relation."""
    first = {}
    more = defaultdict(list)
    pairs = 0
    cubes = [(b+x)**3 for x in range(width+1)]
    for x in combinations_with_replacement(range(width+1), 3):
        s = cubes[x[0]] + cubes[x[1]] + cubes[x[2]]
        if s not in first:
            first[s] = x
            continue
        for y in [first[s], *more[s]]:
            if set(x).isdisjoint(y):
                pairs += 2*len(set(permutations(x)))*len(set(permutations(y)))
        more[s].append(x)
    return pairs


def check(limit=168):
    found = enumerate_above(limit)
    for width in range(136, limit+1):
        m = width // 4
        base = 2*m**3-3*m
        assert base > 4*width**2
        want = {w for w in found if w.width <= width and w.start > base}
        got = {w for w in candidates(width) if w.start > base}
        assert got == want, (width, want-got, got-want)
    print(f"All above-baseline witnesses matched for widths 136..{limit}.")
    count = 0
    for width in range(136, 10001):
        m, j = divmod(width, 4)
        caps = [4*m**3-6*m, 4*m**3+m*m-2*m-1,
                4*m**3+2*m*m-2*m-2, 4*m**3+7*m*m+m-2]
        special = [True, isqrt(4*m-3)**2 == 4*m-3,
                   2*isqrt(m//2)**2 == m, isqrt(m)**2 == m]
        twice = 2*largest(width).start
        assert twice <= caps[j] and (twice == caps[j]) == special[j], width
        for w in candidates(width):
            assert verify(width, w), (width, w)
            count += 1
    print(f"Checked {count} witnesses by direct cubing for widths 136..10000.")
    print("All upper bounds and equality conditions matched for widths 136..10000.")
    assert largest(137).start == largest(138).start == 78535
    assert largest(139).start == 82601
    assert direct_count(97865, 147) == 72
    assert direct_count(97866, 147) == 0
    print("Width 147, ordered disjoint counts at starts 97865 and 97866: 72 and 0.")


if __name__ == "__main__":
    check()
