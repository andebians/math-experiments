"""Exact arithmetic in Q(i) and polynomials over Q(i), for the checks in this folder."""
from fractions import Fraction


class G:
    """a + b i with rational a, b."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = Fraction(re), Fraction(im)

    def __add__(self, o): o = g(o); return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__
    def __neg__(self): return G(-self.re, -self.im)
    def __sub__(self, o): o = g(o); return G(self.re - o.re, self.im - o.im)
    def __rsub__(self, o): return g(o) - self
    def __mul__(self, o): o = g(o); return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__
    def conj(self): return G(self.re, -self.im)
    def norm(self): return self.re * self.re + self.im * self.im
    def inv(self):
        n = self.norm()
        return G(self.re / n, -self.im / n)
    def __truediv__(self, o): return self * g(o).inv()
    def __rtruediv__(self, o): return g(o) * self.inv()
    def __eq__(self, o):
        if not isinstance(o, (G, int, Fraction)):
            return NotImplemented
        o = g(o)
        return self.re == o.re and self.im == o.im
    def __hash__(self): return hash((self.re, self.im))
    def __bool__(self): return bool(self.re or self.im)
    def __repr__(self): return f"({self.re}{'+' if self.im >= 0 else ''}{self.im}i)"


def g(x):
    return x if isinstance(x, G) else G(x)


I = G(0, 1)


# polynomials: lists of coefficients, lowest degree first, without trailing zeros
def trim(p):
    p = [g(c) for c in p]
    while p and not p[-1]:
        p.pop()
    return p


def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[k] if k < len(p) else G()) + (q[k] if k < len(q) else G()) for k in range(n)])


def scale(c, p):
    return trim([g(c) * a for a in p])


def mul(p, q):
    if not p or not q:
        return []
    r = [G() for _ in range(len(p) + len(q) - 1)]
    for a, x in enumerate(p):
        if x:
            for b, y in enumerate(q):
                r[a + b] = r[a + b] + x * y
    return trim(r)


def divmod_(p, q):
    p, out = list(p), [G() for _ in range(max(0, len(p) - len(q) + 1))]
    lead = q[-1].inv()
    while len(p) >= len(q):
        c, s = p[-1] * lead, len(p) - len(q)
        out[s] = c
        for k, b in enumerate(q):
            p[s + k] = p[s + k] - c * b
        p = trim(p)
    return trim(out), p


def monic(p):
    return scale(p[-1].inv(), p) if p else p


def gcd(p, q):
    while q:
        p, q = q, divmod_(p, q)[1]
    return monic(p)


def derivative(p):
    return trim([k * c for k, c in enumerate(p)][1:])


def odd_part(p):
    """Monic squarefree polynomial whose roots are the roots of odd multiplicity of p."""
    p = monic(p)
    result = [G(1)]
    k = 1
    # Yun's algorithm: p = a1 a2^2 a3^3 ... with squarefree, pairwise coprime a_k
    c = gcd(p, derivative(p)) if len(p) > 1 else [G(1)]
    w = divmod_(p, c)[0]
    while len(w) > 1:
        y = gcd(w, c)
        a = divmod_(w, y)[0]
        if k % 2:
            result = mul(result, a)
        w, c, k = y, divmod_(c, y)[0], k + 1
    return monic(result)


def coprime_base(polys):
    """Pairwise coprime monic squarefree polynomials such that every given squarefree
    polynomial is a product of some of them."""
    base = []
    for p in polys:
        todo = [monic(p)]
        while todo:
            q = todo.pop()
            if len(q) <= 1:
                continue
            for k, b in enumerate(base):
                d = gcd(q, b)
                if len(d) > 1:
                    base.pop(k)
                    rest = divmod_(b, d)[0]
                    base.append(d)
                    if len(rest) > 1:
                        base.append(rest)
                    todo.append(divmod_(q, d)[0])
                    break
            else:
                base.append(q)
    return base


def rank_gf2(rows):
    rows, r = [x for x in rows if x], 0
    while rows:
        p = rows.pop()
        r += 1
        low = p & -p
        rows = [y for y in (x ^ p if x & low else x for x in rows) if y]
    return r


def genus_multiquadratic(functions):
    """Genus of C(s)(sqrt f_1, ..., sqrt f_n) for non-zero polynomials f_k over Q(i).

    The field is a compositum of quadratic extensions of C(s). Let 2^m be its degree and b the
    number of places of C(s) at which some f_k has odd order. All ramification indices are 1 or
    2, so Riemann-Hurwitz gives 2g - 2 = 2^m (-2) + b 2^(m-1).
    Returns (genus, b)."""
    odd = [odd_part(f) for f in functions]
    base = coprime_base(odd)
    rows, branch, infinity = [], 0, False
    for f, o in zip(functions, odd):
        bits = 0
        for k, q in enumerate(base):
            if len(gcd(o, q)) > 1:
                bits |= 1 << k
        rows.append(bits)
        if (len(f) - 1) % 2:
            infinity = True
    branch = sum(len(q) - 1 for q in base) + (1 if infinity else 0)
    m = rank_gf2(rows)
    twice = (branch - 4) * 2 ** m + 4          # 4 g
    assert twice % 4 == 0 and twice >= 0
    return twice // 4, branch
