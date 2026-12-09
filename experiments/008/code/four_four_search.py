#!/usr/bin/env python3
"""Numerical search for curves of bidegree (4,4) with multiplicities 3,1,2,...,2 (Subsection 4.2
of the note, Proposition 4.14).  Standard library only.

In the normal form a_T = 0, a_S = 1, a_{D*} = oo, Q_S = oo, R_S = i of Proposition 4.14 (a):
    F_oo = (t^2 + eta_1 t + eta_0)(t - conj E_1)(t - conj E_2),
    F_0  = F_oo + kappa (t - E_2)(t - i)^2,      z = F_0 / F_oo,
with unknowns u = (eta_1, eta_0, Re kappa, Im kappa, Re E_1, Im E_1, Re E_2, Im E_2).  In the
code, A, B, P1, P2, beta, gamma, kap and W stand for F_0, F_oo, E_1, E_2, eta_1, eta_0, kappa
and Wr of the note; in resid(), c is z(R).  The residuals are
    (N1) the imaginary parts of the coefficients of t^0..t^4 of F_0(t)(t - conj E_1);
    (N2) for each root R of Wr = F_0' F_oo - F_0 F_oo' other than i (i is always a root, since
         F_0 - F_oo has a double root at i; the program discards the computed root nearest to
         i), with q = (F_0 - z(R) F_oo)/(t - R)^2 = g2 t^2 + g1 t + g0: Im(g1 conj g2),
         Im(g0 conj g2) and Im(g0 conj g1), divided by |g0|^2 + |g1|^2 + |g2|^2.
A curve of this type gives a zero of all residuals with E_1, E_2 not real, kappa != 0 and six
distinct roots of Wr.  The program minimises the sum of the squares of the residuals by the
Levenberg-Marquardt method (finite-difference Jacobian, 200 iterations) from TRIALS random
starting points.  For the final point of each run it computes the sum of squares (cost) and
    nondeg = min(|Im E_1|, |Im E_2|, |E_1 - E_2|, |kappa|, smallest distance between roots of Wr),
    size   = max(|eta_1|, |eta_0|, |kappa|, |E_1|, |E_2|).
A final point with cost < 1e-20 and nondeg > 1e-4 is printed as CANDIDATE.  At the end the
program prints the number of runs, of runs aborted by a floating-point exception, and of finished
runs; the number of runs with cost < 1e-4 and how many of them are near a degeneration
(nondeg < 1e-2 or size > 20); the number of candidates; and cost, nondeg, size and u for the
eight runs with the smallest cost.  This search proves nothing: it can miss solutions, and its
output is numerical evidence only.

Usage: python3 four_four_search.py SEED TRIALS
"""
import cmath, math, random, sys

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]

def psub(p, q):
    return padd(p, [-c for c in q])

def pscale(p, c):
    return [c * x for x in p]

def pmul(p, q):
    r = [0j] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r

def peval(p, x):
    r = 0j
    for c in reversed(p):
        r = r * x + c
    return r

def pderiv(p):
    return [i * p[i] for i in range(1, len(p))] if len(p) > 1 else [0j]

def lin(r):  # t - r
    return [-r, 1]

def roots(p, iters=2000):
    p = [complex(c) for c in p]
    while len(p) > 1 and abs(p[-1]) < 1e-300:
        p.pop()
    n = len(p) - 1
    if n < 1:
        return []
    q = [c / p[-1] for c in p]
    R = 1 + max(abs(c) for c in q[:-1])
    z = [R * cmath.exp(2j * math.pi * (k + 0.3) / n) * (0.8 + 0.2 * k / n) for k in range(n)]
    for _ in range(iters):
        delta = 0
        for i in range(n):
            num = peval(q, z[i])
            den = 1
            for j in range(n):
                if j != i:
                    den *= (z[i] - z[j])
            if den == 0:
                den = 1e-300
            w = z[i] - num / den
            delta = max(delta, abs(w - z[i]))
            z[i] = w
        if delta < 1e-16 * (1 + max(abs(x) for x in z)):
            break
    dq = pderiv(q)
    out = []
    for x in z:
        for _ in range(5):
            d = peval(dq, x)
            if d == 0:
                break
            x = x - peval(q, x) / d
        out.append(x)
    return out

def solve(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[piv][c]) < 1e-300:
            raise ZeroDivisionError
        M[c], M[piv] = M[piv], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                for k in range(c, n + 1):
                    M[r][k] -= f * M[c][k]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n] - sum(M[r][k] * x[k] for k in range(r + 1, n))
        x[r] = s / M[r][r]
    return x

def lm(F, x, iters=300, tol=1e-28, h=1e-7):
    lam = 1e-3
    r = F(x)
    cost = sum(v * v for v in r)
    n = len(x)
    for it in range(iters):
        J = []
        for j in range(n):
            xp = x[:]
            step = h * (1 + abs(x[j]))
            xp[j] += step
            rp = F(xp)
            J.append([(rp[i] - r[i]) / step for i in range(len(r))])
        # J[j][i] = d r_i / d x_j
        JTJ = [[sum(J[a][i] * J[b][i] for i in range(len(r))) for b in range(n)] for a in range(n)]
        JTr = [sum(J[a][i] * r[i] for i in range(len(r))) for a in range(n)]
        improved = False
        for _ in range(12):
            A = [[JTJ[a][b] + (lam * (1 + JTJ[a][a]) if a == b else 0) for b in range(n)] for a in range(n)]
            try:
                dx = solve(A, [-v for v in JTr])
            except ZeroDivisionError:
                lam *= 10
                continue
            xn = [x[i] + dx[i] for i in range(n)]
            try:
                rn = F(xn)
            except (ZeroDivisionError, OverflowError, ValueError):
                lam *= 10
                continue
            cn = sum(v * v for v in rn)
            if cn < cost:
                x, r, cost = xn, rn, cn
                lam = max(lam / 5, 1e-15)
                improved = True
                break
            lam *= 10
        if not improved or cost < tol:
            break
    return x, cost

def polys(u):
    beta, gamma = u[0], u[1]
    kap = complex(u[2], u[3]); P1 = complex(u[4], u[5]); P2 = complex(u[6], u[7])
    B = pmul(pmul([gamma, beta, 1], lin(P1.conjugate())), lin(P2.conjugate()))
    A = padd(B, pscale(pmul(pmul(lin(P2), lin(1j)), lin(1j)), kap))
    return A, B, P1, P2, kap

def divroot(p, R):
    n = len(p) - 1; out = [0j] * n; acc = p[n]; out[n - 1] = acc
    for i in range(n - 1, 0, -1):
        acc = p[i] + acc * R; out[i - 1] = acc
    return out

def crit(A, B):
    W = psub(pmul(pderiv(A), B), pmul(A, pderiv(B)))
    return roots(W)

def resid(u, detail=False):
    A, B, P1, P2, kap = polys(u)
    L = pmul(A, lin(P1.conjugate()))
    res = [c.imag for c in L[:5]]
    cs = crit(A, B)
    cs.sort(key=lambda c: abs(c - 1j))
    info = []
    for R in cs[1:]:
        c = peval(A, R) / peval(B, R)
        G = psub(A, pscale(B, c))
        q = divroot(divroot(G, R), R)
        g0, g1, g2 = q[0], q[1], q[2]
        nrm = abs(g0) ** 2 + abs(g1) ** 2 + abs(g2) ** 2
        res += [(g1 * g2.conjugate()).imag / nrm, (g0 * g2.conjugate()).imag / nrm,
                (g0 * g1.conjugate()).imag / nrm]
        info.append((R, c, q))
    if detail:
        return res, info
    return res

def rand_u(rng):
    return [rng.gauss(0, 2), rng.gauss(0, 2) + 2, rng.gauss(0, 2), rng.gauss(0, 2),
            rng.gauss(0, 2), rng.gauss(0, 2), rng.gauss(0, 2), rng.gauss(0, 2)]

def nondeg(u):
    A, B, P1, P2, kap = polys(u)
    cs = crit(A, B)
    sep = min(abs(cs[i] - cs[j]) for i in range(6) for j in range(i))
    return min(abs(P1.imag), abs(P2.imag), abs(P1 - P2), abs(kap), sep)


def size(u):
    A, B, P1, P2, kap = polys(u)
    return max(abs(u[0]), abs(u[1]), abs(kap), abs(P1), abs(P2))


if __name__ == '__main__':
    seed = int(sys.argv[1]); trials = int(sys.argv[2])
    rng = random.Random(seed)
    out = []
    failed = 0
    for tr in range(trials):
        u0 = rand_u(rng)
        try:
            u, cost = lm(resid, u0, iters=200)
            nd = nondeg(u)
        except (ZeroDivisionError, OverflowError, ValueError):
            failed += 1
            continue
        out.append((cost, nd, size(u), tr, u))
        if cost < 1e-20 and nd > 1e-4:
            print('CANDIDATE', tr, cost, nd, u); sys.stdout.flush()
    out.sort(key=lambda x: x[0])
    print(f'seed {seed}: {trials} starting points, {failed} aborted, {len(out)} finished')
    small = [x for x in out if x[0] < 1e-4]
    degen = [x for x in small if x[1] < 1e-2 or x[2] > 20]
    print(f'final cost < 1e-4: {len(small)}; of these near a degeneration '
          f'(nondeg < 1e-2 or size > 20): {len(degen)}')
    print(f'candidates (cost < 1e-20, nondeg > 1e-4): '
          f'{sum(1 for x in out if x[0] < 1e-20 and x[1] > 1e-4)}')
    print('best 8: cost, nondeg, size, u')
    for cost, nd, sz, tr, u in out[:8]:
        print(f'{cost:.2e} {nd:.2e} {sz:.1f}', [round(v, 5) for v in u])
