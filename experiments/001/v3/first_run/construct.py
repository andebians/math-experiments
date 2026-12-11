"""Explicit optimal orderings for the box D = [n_1] x ... x [n_r]  (all n_i >= 2).

build(dims) returns a list of all vertices of D (tuples with coordinates 1..n_i) in the order
described in RESULT.md, section 6.  Nothing in this file evaluates distances: the ordering is a
certificate, and check.py verifies it with nothing but |x - y|.

Notation (see RESULT.md): X_i = 2 v_i - (n_i + 1) is the doubled centred coordinate, the sign
vector of v on the even sides is sigma(v), on the odd sides tau(v).
"""
from itertools import product
from math import prod


def sgn(x):
    return (x > 0) - (x < 0)


def neg(t):
    return tuple(-x for x in t)


def gray_ternary(n, c):
    """Reflected ternary Gray path on {-1,0,1}^n from (-c)^n to (c)^n."""
    if n == 0:
        return [()]
    sub = gray_ternary(n - 1, c)
    out = []
    for idx, digit in enumerate((-c, 0, c)):
        seq = sub if idx % 2 == 0 else sub[::-1]
        out += [(digit,) + s for s in seq]
    return out


def reps_all_odd(q):
    """One representative of each antipodal pair of non-zero sign vectors in {-1,0,1}^q,
    consecutive ones weakly agreeing, the last one a unit vector (Lemma 6.1(i))."""
    out = []
    eps, c = 1, 1
    for j in range(q):
        for rho in gray_ternary(q - j - 1, c):
            out.append((0,) * j + (eps,) + rho)
        eps, c = c, -c
    return out


def ham_W(q):
    """Hamiltonian path of the weak-agreement graph on {-1,0,1}^q minus 0, q >= 2 (Lemma 6.1(ii))."""
    if q == 2:
        return [(1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]
    H = ham_W(q - 1)
    z = (0,) * (q - 1)
    return ([h + (1,) for h in H] + [z + (1,)] + [h + (0,) for h in H]
            + [z + (-1,)] + [h + (-1,) for h in H])


def gray_binary(n):
    """Reflected binary Gray code on {-1,1}^n."""
    if n == 0:
        return [()]
    sub = gray_binary(n - 1)
    return [(1,) + s for s in sub] + [(-1,) + s for s in sub[::-1]]


def build(dims):
    r = len(dims)
    assert all(n >= 2 for n in dims)
    E = [i for i in range(r) if dims[i] % 2 == 0]
    O = [i for i in range(r) if dims[i] % 2 == 1]
    k, q = len(E), len(O)
    a = prod(dims[i] // 2 for i in E)

    # group the vertices by (sigma, tau); inside a group, innermost first
    groups = {}
    for v in product(*[range(1, n + 1) for n in dims]):
        X = [2 * v[i] - (dims[i] + 1) for i in range(r)]
        key = (tuple(sgn(X[i]) for i in E), tuple(sgn(X[i]) for i in O))
        groups.setdefault(key, []).append((sum(abs(x) for x in X), v))
    for key in groups:
        groups[key].sort()
        groups[key] = [v for _, v in groups[key]]

    zero = (0,) * q
    order = []

    if k == 0:
        # centre, then tau, -tau, tau, -tau, ... for tau along reps_all_odd; innermost vertices last
        order.append(groups[((), zero)][0])
        for tau in reps_all_odd(q):
            P = groups[((), tau)][::-1]
            M = groups[((), neg(tau))][::-1]
            for x, y in zip(P, M):
                order.append(x)
                order.append(y)
        return order

    def run(tokens, e):
        """Traverse one antipodal class {e, -e}: side A = orthant e, side B = orthant -e.
        Token 0 is a single vertex of odd type 0, token rho != 0 is the block U_rho."""
        A, B = e, neg(e)
        zA = list(groups[(A, zero)])            # innermost first: the central vertex of A leads
        zB = list(groups[(B, zero)])[::-1]      # innermost last: the central vertex of B closes
        phase = 0                               # 0: next vertex on side A, 1: on side B
        for tok in tokens:
            if tok == zero:
                order.append(zA.pop(0) if phase == 0 else zB.pop(0))
                phase ^= 1
            else:
                UA = groups[(A, tok)][::-1]     # outermost first, innermost last
                UB = groups[(B, neg(tok))][::-1]
                for x, y in zip(UA, UB):
                    if phase == 0:
                        order.append(x)
                        order.append(y)
                    else:
                        order.append(y)
                        order.append(x)
        assert not zA and not zB

    entries = [(1,) + g for g in gray_binary(k - 1)]   # one orthant per class, a path in Q_k
    plus, minus = (1,), (-1,)

    if q == 1 and a == 1:
        Z = zero
        if k == 1:                               # the exceptional boxes 2 x odd
            run([Z, plus, Z, minus], entries[0])
            return order
        C = len(entries)
        run([Z, plus, Z, minus], entries[0])     # ends at a vertex (B, +)
        last = 1
        for j in range(1, C - 1):
            if last == 1:
                run([minus, Z, Z, plus], entries[j])   # (A,-) ... (B,-)
                last = -1
            else:
                run([plus, Z, Z, minus], entries[j])   # (A,+) ... (B,+)
                last = 1
        if last == 1:
            run([minus, Z, plus, Z], entries[C - 1])
        else:
            run([plus, Z, minus, Z], entries[C - 1])
        return order

    if q == 0:
        tokens = [zero] * (2 * a)
    elif q == 1:                                  # here a >= 2
        tokens = [zero, plus, zero, minus] + [zero] * (2 * a - 2)
    else:
        tokens = [zero] + ham_W(q) + [zero] * (2 * a - 1)
    for e in entries:
        run(tokens, e)
    return order
