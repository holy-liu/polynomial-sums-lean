"""Check cubic sum defects independently by direct integer arithmetic."""

from collections import defaultdict
from itertools import combinations_with_replacement, combinations
from math import isqrt
from boundary import boundary


def spread(x):
    return 3*sum(t*t for t in x) - sum(x)**2


def verify(b, h, x, y):
    """Require the larger ordinary sum on the left, allowing repetitions."""
    assert 0 < b and min(*x, *y) >= 0 and max(*x, *y) <= h
    assert sum((b+t)**3 for t in x) == sum((b+t)**3 for t in y)
    d = sum(x) - sum(y)
    assert d > 0 and d % 6 == 0
    assert 9*d*b+2*d*h+3*d*d < 6*h*h
    loss = spread(x) + h*sum(min(t, h-t) for t in y)
    if h*h <= 2*b*d:
        assert loss+3*b*d+d*d <= 2*h*h
    if h*h <= 12*b:
        assert d == 6 and loss <= 2*h*h-18*b-36
    if h >= 256 and len(set(y)) == 3:
        a = 18*b-2*h*h+7*h+26
        assert a < 0 or 2*a*a < h
        if 18*b >= 2*h*h-7*h-36:
            assert sorted(y) == [0, 1, h]


def direct(limit=90):
    """All equal-cube collisions in [1,limit], without a sum restriction."""
    rows = defaultdict(list)
    count = 0
    for x in combinations_with_replacement(range(1, limit+1), 3):
        total = sum(v**3 for v in x)
        for y in rows[total]:
            if sum(x) == sum(y):
                continue
            b = min(x[0], y[0])
            h = max(x[2], y[2])-b
            l, r = sorted([x, y], key=sum, reverse=True)
            verify(b, h, tuple(v-b for v in l), tuple(v-b for v in r))
            count += 1
        rows[total].append(x)
    print("Direct collisions with unequal ordinary sums:", count)


def family(limit=10000):
    for n in range(2, limit+1):
        b = 4*n**4+15*n*n+12
        h = 6*n*n+13
        x = (2*n*n+6, 2*n*n+7-n, 2*n*n+7+n)
        y = (0, 1, h)
        assert len(set(x+y)) == 6
        assert 18*b == 2*h*h-7*h-31
        verify(b, h, x, y)
    print("Family members checked:", limit-1)


def near(h):
    """Use stability alone, without assuming the forced triple or uniqueness."""
    seen = {}
    edge = list(range(8)) + list(range(h-7, h+1))
    for y in combinations(edge, 3):
        budget = 7*h - h*sum(min(t, h-t) for t in y)
        if budget < 0:
            continue
        s = sum(y)+6
        radius = isqrt(2*budget)
        lo = max(0, (s-radius+2)//3)
        hi = min(h, (s+radius)//3)
        sy2 = sum(v*v for v in y)
        sy3 = sum(v**3 for v in y)
        for u in range(lo, s//3+1):
            for v in range(max(u+1, s-u-hi), (s-u+1)//2):
                w = s-u-v
                x = (u, v, w)
                if len(set(x+y)) != 6 or spread(x) > budget:
                    continue
                # The common translation solves 18*b^2 + p*b + q = 0.
                p = 3*(u*u+v*v+w*w-sy2)
                q = u**3+v**3+w**3-sy3
                delta = p*p-72*q
                if delta < 0:
                    continue
                root = isqrt(delta)
                if root*root != delta:
                    continue
                for num in {-p+root, -p-root}:
                    b, rem = divmod(num, 36)
                    if rem or 18*b < 2*h*h-7*h-36:
                        continue
                    verify(b, h, x, y)
                    assert b not in seen
                    seen[b] = (x, y)
    return seen


def pell(count=12):
    s, p = 0, 8
    for _ in range(count):
        assert p*(p+1) == 425*s*s+359*s+72
        h = 3000*s*s+2580*s+547
        b = 1000000*s**4+1720000*s**3+1103100*s**2+312612*s+33032
        a = 1000*s*s+855*s+182
        x = (a-p, a+15*s+7, a+1+p)
        assert 1 < x[0] < x[1] < x[2] < h
        assert 18*b-2*h*h+7*h == 36*s-13
        if s >= 10:
            assert 3*(36*s-13)**2 >= h
        verify(b, h, x, (0, 1, h))
        s, p = (41270070401*s+2001892464*p+18431481848,
                850804297200*s+41270070401*p+379974732488)
    print("Pell recurrence members checked:", count)


def limit_family(residue, count=10000):
    """Use the middle-root parametrization rather than the expanded Lean polynomials."""
    for n in range(count):
        t = 126*n+residue
        d = (4*t*t-15*t-18)//42
        z = d+t-2
        k = (3*z+16-d)//2
        h = ((z+2)*(4*z*z+z-32)//d - 3*z+38)//2
        u = 3*z+2*t+12
        b = (2*h*h-7*h-36+k)//18
        x = tuple((v+h+7)//3 for v in ((-z-u)//2, z, (-z+u)//2))
        assert 1 < x[0] < x[1] < x[2] < h
        assert 18*b - 2*h*h + 7*h == k-36
        assert h == 2*(z+2)**2+(2*t-9)*(z+2)+2*t*t+27*t//2+13
        assert u == 3*(z+2)+2*t+6
        if residue == 12:
            assert k-36 == 1512*n*n+432*n-4
        else:
            assert k-36 == 1512*n*n+2592*n+1076
        assert h < 2*(k-3)**2 and k > 3
        verify(b, h, x, (0, 1, h))
    print("Polynomial family checked, t mod 126 =", residue, "cases:", count)


if __name__ == "__main__":
    direct()
    family()
    pell()
    limit_family(12)
    limit_family(102)
    hits = [(h, b) for h in range(256, 321) for b in near(h)]
    print("Near-boundary hits for widths 256..320:", hits)
    assert (307, 10351) in hits
    assert hits == [(h, b) for h in range(256, 321) for b, x, y in boundary(h)]
    more = [(h, b, 18*b-2*h*h+7*h+36) for h in range(256, 20001)
            for b, x, y in boundary(h)]
    others = [row for row in more if row[2] != 5]
    assert len(more) == 53 and others == [(547, 33032, 23), (1660, 305532, 32)]
    print("Boundary hits through 20000:", len(more), "outside k=5:", others)
