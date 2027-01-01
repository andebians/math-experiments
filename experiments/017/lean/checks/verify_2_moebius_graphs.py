#!/usr/bin/env python3
"""Curves over graphs of Moebius maps: an exhaustive search for each set of anchors.

In the coordinates z = x + i y, w = x - i y the squared distance to the anchor a is
(z - a)(w - conj a). The proof of Theorem 1(a) shows that a curve of genus at most one lies over
the graph w = M(z) of a Moebius map M, and that at most four points of the z-line are places of
odd order of some f_a = (z - a)(M(z) - conj a). If there are at least eight anchors, then at
least three of them satisfy M(a) = conj a, and three values determine M. So for a given set of
anchors all such M are found by going through the triples of anchors.

For each set of anchors the program compares
  (1) the maps M, one for each triple, with at most four places of odd order, and
  (2) the reflections of all lines and circles to which the anchors are adapted, found by going
      through all lines and circles that contain enough anchors.
The theorem says that (1) and (2) agree. Everything is exact. The program checks examples; it
does not prove the theorem.
"""
import itertools
import random
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauss import G, I, g

INF = "infinity"


def normal(m):
    """Representative of a 2x2 matrix up to scalars."""
    lead = next(c for c in m if c)
    return tuple(c / lead for c in m)


def matmul(m, k):
    (a, b, c, d), (p, q, r, s) = m, k
    return (a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s)


def to_standard(z1, z2, z3):
    """The matrix of the Moebius map that sends z1, z2, z3 to 0, 1, infinity."""
    return (z2 - z3, -z1 * (z2 - z3), z2 - z1, -z3 * (z2 - z1))


def interpolate(zs):
    """The Moebius map M with M(z) = conj z at the three given points."""
    a, b, c, d = to_standard(*(z.conj() for z in zs))
    return normal(matmul((d, -b, -c, a), to_standard(*zs)))


def apply(m, z):
    a, b, c, d = m
    if z == INF:
        return a / c if c else INF
    den = c * z + d
    return (a * z + b) / den if den else INF


def odd_places(m, anchors):
    """Places of odd order of the functions (z - a)(M(z) - conj a)."""
    a, b, c, d = m
    inverse = (d, -b, -c, a)
    pole = apply(inverse, INF)
    odd = set()
    for z in anchors:
        order = {}
        for place, k in ((z, 1), (INF, -1), (apply(inverse, z.conj()), 1), (pole, -1)):
            order[place] = order.get(place, 0) + k
        odd |= {p for p, k in order.items() if k % 2}
    return odd


def line_through(p, q):
    """Reflection z -> u conj(z) + v in the line through p and q, as the map w = (z - v)/u on the
    complexified line (w = conj z on the real line)."""
    u = (q - p) / (q - p).conj()
    v = p - u * p.conj()
    return (lambda z: u * z.conj() + v), normal((G(1), -v, G(0), u))


def circle_through(p, q, r):
    """Centre c, squared radius s, inversion, and the map w = conj c + s/(z - c)."""
    # |z|^2 - 2 Re(conj c z) + k = 0 at the three points
    a1, a2, a3 = (q - p).re, (q - p).im, (q.norm() - p.norm()) / 2
    b1, b2, b3 = (r - p).re, (r - p).im, (r.norm() - p.norm()) / 2
    det = a1 * b2 - a2 * b1
    if det == 0:
        return None
    c = G((a3 * b2 - a2 * b3) / det, (a1 * b3 - a3 * b1) / det)
    s = (p - c).norm()
    cc = c.conj()
    return c, (lambda z: c + g(s) / (z - c).conj()), normal((cc, g(s) - cc * c, G(1), -c))


def adapted_maps(anchors):
    """The maps of all lines and circles to which the set of anchors is adapted."""
    n, found = len(anchors), set()
    for p, q in itertools.combinations(anchors, 2):
        mirror, m = line_through(p, q)
        off = [z for z in anchors if mirror(z) != z]
        if n - len(off) >= n - 4 and (not off or any(
                all(z in (s, mirror(s), t, mirror(t)) for z in off)
                for s in off for t in off)):
            found.add(m)
    for p, q, r in itertools.combinations(anchors, 3):
        circle = circle_through(p, q, r)
        if circle is None:
            continue
        c, mirror, m = circle
        off = [z for z in anchors if z != c and mirror(z) != z]
        if not off or any(all(z in (s, mirror(s)) for z in off) for s in off):
            found.add(m)
    return found


def few_odd_places(anchors):
    found = set()
    for triple in itertools.combinations(anchors, 3):
        m = interpolate(triple)
        if len(odd_places(m, anchors)) <= 4:
            found.add(m)
    return found


def rational_circle(c, r, s):
    d = 1 + s * s
    return c + g(r) * G((1 - s * s) / d, 2 * s / d)


def configuration(rng):
    """Eight to ten distinct points, not on a line, often close to an adapted configuration."""
    small = lambda: Q(rng.randint(-5, 5), rng.choice([1, 1, 2]))
    while True:
        points = []
        def put(z):
            if z not in points:
                points.append(z)
        kind, n = rng.randrange(5), rng.randint(8, 10)
        if kind == 0:                                   # real axis with pairs
            for _ in range(rng.choice([1, 2, 2, 3])):
                z = G(small(), small())
                put(z)
                if rng.random() < 0.8:
                    put(z.conj())
            while len(points) < n:
                put(G(small()))
        elif kind == 1:                                 # circle, centre, inverse pair
            c, r = G(small(), small()), Q(rng.randint(1, 4))
            if rng.random() < 0.7:
                put(c)
            for _ in range(rng.choice([0, 1, 1, 2])):
                z = G(small(), small())
                if z != c:
                    put(z)
                    if rng.random() < 0.8:
                        put(c + g(r * r) / (z - c).conj())
            while len(points) < n:
                put(rational_circle(c, r, small()))
        elif kind == 2:                                 # two lines: two adapted loci possible
            for k in range(1, 5):
                put(G(k * rng.choice([1, -1])))
                put(G(0, k * rng.choice([1, -1])))
        elif kind == 3:                                 # symmetric about both axes
            z = G(small(), small())
            for p in (z, -z, z.conj(), -z.conj(), G(1), G(-1), I, -I, G(0), G(2), G(-2)):
                if len(points) < n:
                    put(p)
        else:
            while len(points) < n:
                put(G(small(), small()))
        if len(points) >= 8 and any(
                ((q - points[0]) * (points[1] - points[0]).conj()).im for q in points[2:]):
            return points


def main():
    rng = random.Random(1701)
    histogram, tested = {}, 0
    for _ in range(260):
        anchors = configuration(rng)
        left, right = few_odd_places(anchors), adapted_maps(anchors)
        assert left == right, (anchors, left, right)
        histogram[len(left)] = histogram.get(len(left), 0) + 1
        tested += 1
    assert set(histogram) >= {0, 1, 2}
    print(f"{tested} sets of 8 to 10 noncollinear anchors: both lists agree")
    print("number of adapted lines and circles -> number of sets:", dict(sorted(histogram.items())))


if __name__ == "__main__":
    main()
