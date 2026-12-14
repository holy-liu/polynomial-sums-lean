"""Enumerate unbalanced disjoint six-distinct solutions near the quadratic bound.

For H >= 256, seek b with 18*b >= 2*H**2 - 7*H - 36.
Each result gives the start and two sorted triples of offsets.
"""

from math import isqrt
from argparse import ArgumentParser


def boundary(h):
    if h < 256:
        raise ValueError("width must be at least 256")
    y = (0, 1, h)
    radius = isqrt(h // 2)
    for z in range(-radius, radius+1):
        k, rem = divmod(h*(3*z+16) - 2*z**3 - 18*z - 272, 2*h+3*z-38)
        if rem or k < 0:
            continue
        b, rem = divmod(2*h*h-7*h-36+k, 18)
        if rem or b <= 0:
            continue
        v = h-6-k
        disc = 6*v - 3*z*z
        if disc <= 0:
            continue
        u = isqrt(disc)
        if u*u != disc or (u+z) % 2:
            continue
        shifts = ((-z-u)//2, z, (-z+u)//2)
        if any((t+h+7) % 3 for t in shifts):
            continue
        x = tuple((t+h+7)//3 for t in shifts)
        if not 1 < x[0] < x[1] < x[2] < h:
            continue
        if sum(x) - sum(y) != 6:
            continue
        if sum((b+t)**3 for t in x) != sum((b+t)**3 for t in y):
            continue
        yield b, x, y


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("widths", type=int, nargs="+")
    for h in parser.parse_args().widths:
        print(h, list(boundary(h)))
