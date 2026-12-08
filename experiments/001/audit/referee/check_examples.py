"""Checks of the concrete orderings printed in the note (Example after Prop. 'lower',
Remark 'indep'), using the definitions of the note and |x-y| on original coordinates."""
from common import S_of, c_of, formula, points, dist, length


def parse(s, r):
    toks = s.replace("|", " ").replace(",", " ").split()
    out = []
    for t in toks:
        assert len(t) == r, t
        out.append(tuple(int(ch) for ch in t))
    return out


class Box:
    def __init__(self, sides):
        self.sides = tuple(sides)
        self.r = len(sides)
        self.even = [i for i in range(self.r) if sides[i] % 2 == 0]
        self.k = len(self.even)
        self.two_odd = (self.r == 2 and 2 in sides and any(n % 2 == 1 for n in sides))
        self.pts = points(sides)

    def x(self, v):
        return tuple(2 * v[i] - self.sides[i] - 1 for i in range(self.r))

    def w(self, v):
        return sum(abs(a) for a in self.x(v))

    def central(self, v):
        return self.w(v) == self.k

    def lam(self, u, v):
        xu, xv = self.x(u), self.x(v)
        return sum(min(abs(a), abs(b)) for a, b in zip(xu, xv) if a * b > 0)

    def clashes(self, u, v):
        xu, xv = self.x(u), self.x(v)
        return [i + 1 for i, (a, b) in enumerate(zip(xu, xv)) if a * b > 0]

    def cls(self, v):
        xv = self.x(v)
        s = tuple(1 if xv[i] > 0 else -1 for i in self.even)
        return frozenset([s, tuple(-a for a in s)])

    def is_perm(self, order):
        return sorted(order) == sorted(self.pts)

    def E(self, order):
        k = self.k
        E1 = self.central(order[0]) and self.central(order[-1])
        steps = list(zip(order, order[1:]))
        s = sum(1 for u, v in steps if self.cls(u) != self.cls(v))
        E2 = (s == 2 ** (k - 1) - 1)
        E3 = all(self.lam(u, v) == 0 for u, v in steps if self.cls(u) == self.cls(v))
        E4 = all(self.lam(u, v) == 1 for u, v in steps if self.cls(u) != self.cls(v))
        return E1, E2, E3, E4

    def report(self, name, order):
        print("--", name, "box", "x".join(map(str, self.sides)))
        print("   permutation of D:", self.is_perm(order), " length:", length(order),
              " S=%d c=%d M=%d" % (S_of(self.sides), c_of(self.sides), formula(self.sides)))
        steps = list(zip(order, order[1:]))
        lossy = [(u, v, self.lam(u, v), self.clashes(u, v)) for u, v in steps if self.lam(u, v) != 0]
        print("   steps with loss (u, v, loss, clash coordinates):", lossy)
        print("   endpoints:", order[0], "w=%d" % self.w(order[0]), "central" if self.central(order[0]) else "not central",
              ";", order[-1], "w=%d" % self.w(order[-1]), "central" if self.central(order[-1]) else "not central")
        if self.k >= 1 and not self.two_odd:
            print("   (E1,E2,E3,E4) =", self.E(order))
            cl = [sorted(self.cls(v))[0] for v in order]
            ch = [(order[t], order[t + 1], self.lam(order[t], order[t + 1])) for t in range(len(order) - 1) if cl[t] != cl[t + 1]]
            print("   steps between classes (u, v, loss):", ch)


# Example: 3x3
b = Box((3, 3))
o = parse("22,31,13,32,12,33,11,23,21", 2)
b.report("Example 3x3 (claimed length 23 = 24-1)", o)

# Example: 2x3x4
b = Box((2, 3, 4))
s = "223,131,214,132,213,121,224,122,234,111,233,112 | 133,212,134,211,123,221,124,232,113,231,114,222"
o = parse(s, 3)
b.report("Example 2x3x4 (claimed length 101, only lossy step 112->133 with loss 1, endpoints 223, 222 central)", o)
T0 = o[:12]
T0x = [b.x(v) for v in T0]
# the note: T_0 runs through Omega^+ u Omega^- (even coordinates = 1st and 3rd have a common sign)
print("   first half = vertices whose even coordinates (1st, 3rd) have a common sign:",
      sorted(T0) == sorted(v for v in b.pts if b.x(v)[0] * b.x(v)[2] > 0))
# mirror image: nu_1 changes the sign of every coordinate except the first (the first even side)
mir = []
for v in reversed(T0):
    xv = b.x(v)
    y = (xv[0], -xv[1], -xv[2])
    mir.append(tuple((y[i] + b.sides[i] + 1) // 2 for i in range(3)))
print("   second half = nu_1(reversed first half):", mir == o[12:])

# Remark indep
b = Box((4,))
b.report("Remark: path with 4 vertices, (4,2,3,1), claimed: violates only (E1), length 5 < 7", [(4,), (2,), (3,), (1,)])
b.report("Remark: path with 4 vertices, (3,4,1,2), claimed: violates only (E3), length 5 < 7", [(3,), (4,), (1,), (2,)])
b = Box((2, 2))
b.report("Remark: 2x2, (22,21,11,12), claimed: violates only (E2), length 3 < 5", parse("22,21,11,12", 2))
b = Box((2, 4))
b.report("Remark: 2x4, (23,12,24,11,21,14,22,13), claimed: violates only (E4), step 11->21 loss 3, length 19 < 21",
         parse("23,12,24,11,21,14,22,13", 2))
b.report("Remark: 2x4, (23,12,24,11,14,21,13,22), claimed: optimal, class step 11->14 joins two corners",
         parse("23,12,24,11,14,21,13,22", 2))

# formula examples of the introduction
for sides, S, c, M in [((2, 3, 4), 104, 3, 101), ((3, 3, 3), 108, 1, 107), ((4, 4, 4), 384, 6, 378)]:
    print("intro example", sides, "S,c,M =", S_of(sides), c_of(sides), formula(sides), "claimed", S, c, M,
          "OK" if (S_of(sides), c_of(sides), formula(sides)) == (S, c, M) else "MISMATCH")
# r = 1 and hypercube specialisations
for n in range(2, 60):
    assert formula((n,)) == n * n // 2 - 1
for r in range(1, 12):
    assert formula((2,) * r) == r * 2 ** r - r - 2 ** (r - 1) + 1
print("r=1 formula floor(n^2/2)-1 for n=2..59 and hypercube formula r 2^r - r - 2^(r-1) + 1 for r=1..11: consistent with Theorem 1")
print("hypercube values r=1..8:", [formula((2,) * r) for r in range(1, 9)])
print("square values n=2..10:", [formula((n, n)) for n in range(2, 11)])
