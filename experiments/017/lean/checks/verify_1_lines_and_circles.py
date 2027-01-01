#!/usr/bin/env python3
"""Curves over a given line or circle: genus from Riemann-Hurwitz against the definition.

For a line or circle with a rational parametrization s -> (x(s), y(s)) the curves on the distance
variety over it have the function field C(s)(sqrt f_1, ..., sqrt f_n) with
f_i = (x - a_i)^2 + (y - b_i)^2. Its genus is computed from the polynomials f_i, without using
the theorem. The program compares "genus at most one" with "the set of anchors is adapted", where
adapted is tested literally as in Definition 1, for sets of 8 to 11 anchors: many on the curve,
some at the centre, in mirror pairs, or in general position.

Everything is exact. The program checks examples of Theorem 1(a); it does not prove it.
"""
import itertools
import random
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauss import G, I, add, g, genus_multiquadratic, mul, scale, trim


class Line:
    def __init__(self, u, offset):
        self.u, self.g = u, Q(offset)                       # |u| = 1
        # z(s) = g u + s i u, so x = Re, y = Im for real s; both are linear in s
        a, b = g(offset) * u, I * u
        self.x, self.y, self.den = trim([a.re, b.re]), trim([a.im, b.im]), [G(1)]

    def point(self, s): return g(self.g) * self.u + I * self.u * g(s)
    def contains(self, z): return (self.u.conj() * z).re == self.g
    def mirror(self, z): return z - 2 * ((self.u.conj() * z).re - self.g) * self.u

    def adapted(self, anchors):
        off = [z for z in anchors if not self.contains(z)]
        if not off:
            return True
        return any(all(z in {p, self.mirror(p), q, self.mirror(q)} for z in off)
                   for p, q in itertools.product(off, repeat=2))


class Circle:
    def __init__(self, c, r):
        self.c, self.r = c, Q(r)
        # z(s) = c + r (1 + i s)^2 / (1 + s^2)
        d = [G(1), G(0), G(1)]
        self.den = d
        self.x = add(scale(c.re, d), scale(r, [G(1), G(0), G(-1)]))
        self.y = add(scale(c.im, d), scale(r, [G(0), G(2)]))

    def point(self, s):
        d = 1 + Q(s) ** 2
        return self.c + g(self.r) * G((1 - Q(s) ** 2) / d, 2 * Q(s) / d)
    def contains(self, z): return (z - self.c).norm() == self.r ** 2
    def mirror(self, z): return self.c + g(self.r ** 2) / (z - self.c).conj()

    def adapted(self, anchors):
        off = [z for z in anchors if not self.contains(z) and z != self.c]
        if not off:
            return True
        return any(all(z in {p, self.mirror(p)} for z in off) for p in off)


def genus(curve, anchors):
    fs = []
    for z in anchors:
        dx = add(curve.x, scale(-z.re, curve.den))
        dy = add(curve.y, scale(-z.im, curve.den))
        # dividing by the square curve.den^2 does not change the field
        fs.append(add(mul(dx, dx), mul(dy, dy)))
    return genus_multiquadratic(fs)


def main():
    rng = random.Random(17)
    units = [G(1), I, G(Q(3, 5), Q(4, 5)), G(Q(5, 13), Q(-12, 13)), G(Q(-8, 17), Q(15, 17))]
    small = lambda: Q(rng.randint(-6, 6), rng.choice([1, 1, 2, 3]))
    count = {True: 0, False: 0}
    genera = {}
    for trial in range(900):
        if trial % 2:
            curve = Line(rng.choice(units), small())
        else:
            curve = Circle(G(small(), small()), Q(rng.randint(1, 6), rng.choice([1, 2, 3])))
        anchors = []
        def put(z):
            if z not in anchors:
                anchors.append(z)
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):          # mirror pairs or single points
            z = G(small(), small())
            if curve.contains(z) or (isinstance(curve, Circle) and z == curve.c):
                continue
            put(z)
            if rng.random() < 0.7:
                put(curve.mirror(z))
        if isinstance(curve, Circle) and rng.random() < 0.5:
            put(curve.c)
        n = rng.randint(8, 11)
        while len(anchors) < n:
            put(curve.point(small()))
        value, branch = genus(curve, anchors)
        assert (value <= 1) == curve.adapted(anchors), (type(curve).__name__, anchors, value)
        assert (value <= 1) == (branch <= 4)
        count[value <= 1] += 1
        genera[value] = genera.get(value, 0) + 1
    assert min(count.values()) > 100
    print(f"{count[True]} adapted and {count[False]} other examples; genus <= 1 exactly for the adapted ones")
    print("genera found:", dict(sorted(genera.items())))


if __name__ == "__main__":
    main()
