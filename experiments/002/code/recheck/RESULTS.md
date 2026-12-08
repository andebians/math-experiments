# Independent recheck -- raw results
All scripts were written from scratch for this audit (Python 3 standard library only).
Everything that is used as a proof is exact integer / `fractions.Fraction` arithmetic;
floating point appears only in clearly labelled display/exploration lines.
- working directory: `<PROJECT>/research/boxlines/audit/independent_recheck`
- python: `3.15.2`
- platform: `macOS-27.2.1-arm64-arm-64bit-Mach-O`, 14 CPUs
- date: 2026-12-08 06:59:34

Files: `common.py` (exact polynomial tools: Sturm, Bernstein, root isolation; forms; partitions), `boxes.py` (generic k-box enumeration), `test_tools.py`, `claims_1_2_5.py`, `claim3_real_minimality.py`, `claim3_attacks.py`, `claim6_member.py`, `family_survey.py`, `claim7_published.py`, `claim8_lifting.py`, `heuristic_density.py` (float exploration only), `make_results.py`.

## Summary of verdicts (details and raw outputs below)

| Claim | Verdict | How |
|---|---|---|
| 1 tie identity | CONFIRMED rigorously | exact expansion of both degree-6 forms in Z[s,u]; difference is the zero polynomial |
| 2 positivity / distinctness | CONFIRMED rigorously | the 9 forms and their 36 differences are linear in t=u/s; exact signs at t=-494/100 and t=96/100 |
| 3 global minimality on the real cone | CONFIRMED rigorously | all 3^9 maps (3281 partitions); positivity of 3279 integer polynomials on [-494/100, 96/100] proved twice (Sturm root count = 0; all Bernstein coefficients > 0); unbalanced maps handled via s >= 1 |
| 4 integer theorem | CONFIRMED rigorously (logic) | follows from 1-3 + unique factorisation; additionally brute-forced on all 2219 members with s <= 200000 |
| 5 local conditions | CONFIRMED rigorously | determinants, gcds, explicit residues for p = 2,3,5,7, counting argument (p-1)(p-8) > 0 for p >= 11 |
| 6 smallest member (282,-275) | CONFIRMED rigorously | exact primality, exact enumeration of all 3281 boxes of n, two independent scans of s <= 320, exact bound: s >= 295 gives larger volume |
| 7 published examples | CONFIRMED rigorously | exact enumeration over all divisor triples |
| 8 lifting lemma | CONFIRMED rigorously | proof checked line by line (valid; hypothesis even stronger than needed) + exhaustive test, 0 counterexamples |

No claim was refuted.  Remarks / imprecisions found (none invalidates a claim):

1. R = K as multisets on the ray 3u = -8s, which lies INSIDE the cone (there L11*L13 = L22*L32).
   So "R != K" does not follow from Claims 1-3; it needs unique factorisation (primality + distinctness),
   which also shows that no family member lies on that ray.
2. The cone is not maximal: with s >= 1 Claim 3 holds exactly for 274 - sqrt(77809) < u/s < 53/55
   (about -4.942646 < u/s < 0.963636).  First ties: R with L13<->L21 swapped (left, irrational ratio),
   K with L22<->L33 swapped (right, RATIONAL ratio 53/55: integer points (55j,53j) carry a triple tie,
   but can never have nine prime values).  Beyond the tie rays the theorem's conclusion fails at every
   prime point found (299 points with s <= 200000: unique minimal box, neither R nor K).
3. The hypothesis s >= 1 of the real version is needed (an unbalanced map beats R at s = 7/50, t = 24/25),
   but it has slack: the argument works for all s >= 2/5.
4. Lifting lemma: the proof only uses T^k > n/m for divisors m >= 2, i.e. T^k > n/p_min(n) suffices;
   T^k > n is stronger than needed (failures observed only for T^k < 0.49 n).
5. Smallest member: every cone point with s >= 295 has larger volume than n(282,-275), so a search of
   s <= 294 suffices; s <= 320 is enough.

# Exact commands and raw outputs

## `python3 test_tools.py`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 1.0 s)

```text
1. Sturm counts on (x-1)(x-2)(x-3): ok
2. non-squarefree handling: ok
3. x^2+1: ok
4. Bernstein subdivision behaviour: ok (pieces=2, depth=1 on the near-zero example)
5. isolation of sqrt(2) and of the roots 1..10 of the Wilkinson-10 polynomial: ok
6. randomized cross-check Sturm == Bernstein == truth from constructed roots on 600 random cases: ok
7. isolation recovers constructed rational roots with multiplicities 1..3 (200 cases): ok
8. division/gcd identities: ok
ALL TOOL SELF-TESTS PASSED
```

## `python3 claims_1_2_5.py`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 1.7 s)

```text
==============================================================================
CLAIM 1: half-surface(R) == half-surface(K) as polynomials in s,u
==============================================================================
half-surface(R) = (3643178629600331)*s^6*u^0 + (206329644667742)*s^5*u^1 + (385763073945)*s^4*u^2 + (-84507816700)*s^3*u^3 + (1873565)*s^2*u^4 + (4521342)*s^1*u^5 + (12639)*s^0*u^6
half-surface(K) = (3643178629600331)*s^6*u^0 + (206329644667742)*s^5*u^1 + (385763073945)*s^4*u^2 + (-84507816700)*s^3*u^3 + (1873565)*s^2*u^4 + (4521342)*s^1*u^5 + (12639)*s^0*u^6
difference      = 0
CLAIM 1 identity holds: True
volume(R) - volume(K)           = 0
sum of sides(R) - sum of sides(K) = (11040)*s^3*u^0 + (3948)*s^2*u^1 + (-72)*s^1*u^2
  => (e1(R)-e1(K))/s^3 as polynomial in t=u/s, coefficients by power of t: {0: 11040, 1: 3948, 2: -72}
     content 12  reduced: {0: 920, 1: 329, 2: -6}
     quadratic a2,a1,a0 = -6 329 920  discriminant = 130321
     values at t=-494/100 and t=96/100: [Fraction(-532301, 625), Fraction(768944, 625)]
     vertex t = 329/12 ~ 27.416666666666668  value there = 130321/24  vertex inside cone interval: False
     discriminant >= 0; isqrt = 361  perfect square: True
     a root of e1(R)-e1(K) lies in the cone interval: True
     [float, illustration only] roots t ~ 57.5 -2.6666666666666665

==============================================================================
CLAIM 2: positivity and pairwise distinctness on the closed cone
==============================================================================
  L11/s =  1367 +59 t : value at t=-4.94: 53777/50   at t=0.96: 35591/25    zero at t=-1367/59 (~-23.1695)  positive on cone: True
  L12/s =   277  +1 t : value at t=-4.94: 13603/50   at t=0.96: 6949/25     zero at t=-277 (~-277.0000)  positive on cone: True
  L13/s =    87  -1 t : value at t=-4.94: 4597/50    at t=0.96: 2151/25     zero at t=87 (~87.0000)  positive on cone: True
  L21/s =   107  -1 t : value at t=-4.94: 5597/50    at t=0.96: 2651/25     zero at t=107 (~107.0000)  positive on cone: True
  L22/s =  1877 +65 t : value at t=-4.94: 15559/10   at t=0.96: 9697/5      zero at t=-1877/65 (~-28.8769)  positive on cone: True
  L23/s =   193  +1 t : value at t=-4.94: 9403/50    at t=0.96: 4849/25     zero at t=-193 (~-193.0000)  positive on cone: True
  L31/s =   238  +1 t : value at t=-4.94: 11653/50   at t=0.96: 5974/25     zero at t=-238 (~-238.0000)  positive on cone: True
  L32/s =    61  -1 t : value at t=-4.94: 3297/50    at t=0.96: 1501/25     zero at t=61 (~61.0000)  positive on cone: True
  L33/s =  2273 +71 t : value at t=-4.94: 96113/50   at t=0.96: 58529/25    zero at t=-2273/71 (~-32.0141)  positive on cone: True
all nine forms positive on the closed cone: True
all 36 pairs distinct on the closed cone: True
  nearest coincidence ratio outside the cone: L11 = L12 at t = -545/29 (~-18.7931)
  increasing order at t=-4.94: ['L32', 'L13', 'L21', 'L23', 'L31', 'L12', 'L11', 'L22', 'L33']
  increasing order at t= 0.96: ['L32', 'L13', 'L21', 'L23', 'L31', 'L12', 'L11', 'L22', 'L33']
CLAIM 2 holds: True

==============================================================================
CLAIM 5: local conditions
==============================================================================
pairwise determinants a_i b_j - a_j b_i (36 of them):
   [-37050, -21888, -14976, -14478, -13593, -12675, -10668, -10020, -7680, -6500, -5842, -4966, -384, -364, -338, -299, -254, -46, -45, -26, 20, 39, 84, 280, 300, 325, 345, 6604, 7532, 8450, 8832, 9870, 11430, 14625, 16128, 17394]
pairwise non-proportional: True
each form has coprime coefficients: True [1, 1, 1, 1, 1, 1, 1, 1, 1]
Small primes, brute force over all p^2 residue pairs:
  p=2: admissible pairs = 1 of 4, e.g. (s,u)=(0, 1) mod 2; zero lines mod p: ['u=0*s', 'u=1*s']
  p=3: admissible pairs = 2 of 9, e.g. (s,u)=(0, 1) mod 3; zero lines mod p: ['u=0*s', 'u=1*s', 'u=2*s']
  p=5: admissible pairs = 8 of 25, e.g. (s,u)=(1, 0) mod 5; zero lines mod p: ['s=0', 'u=1*s', 'u=2*s', 'u=3*s']
  p=7: admissible pairs = 18 of 49, e.g. (s,u)=(0, 1) mod 7; zero lines mod p: ['u=0*s', 'u=2*s', 'u=3*s', 'u=4*s', 'u=5*s']
General argument for p >= 11: each form has coprime coefficients, hence is a NONZERO linear
  form mod p; its zero set in F_p^2 is a line through 0 (p points).  Nine such lines cover at
  most 9(p-1)+1 points, and p^2 - (9(p-1)+1) = (p-1)(p-8) > 0 for p > 8.
    check p=11: (p-1)(p-8) = 30 > 0
    check p=13: (p-1)(p-8) = 60 > 0
Sanity check of the general argument by brute force for all primes 11 <= p < 400:
  failures: []   smallest admissible fraction among them: p=11 (30 of 121)
  primes dividing at least one pairwise determinant: [2, 3, 5, 7, 13, 19, 23, 47, 127, 167, 191, 197, 223, 269]
Necessary congruences for a member of the family (from p=2,3):
  p=2 forces (s,u) = (0,1) mod 2; p=3 forces s = 0 mod 3, u != 0 mod 3.
CLAIM 5 holds: True
```

## `python3 claim3_real_minimality.py`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 4.1 s)

```text
Interval I = [-247/50, 24/25]
all nine l_i(t) > 1 on I: True
f_R(t) coefficients (low->high): [3643178629600331, 206329644667742, 385763073945, -84507816700, 1873565, 4521342, 12639]
f_R == f_K (dehomogenised tie identity): True
f_R > 0 on I: True
number of unordered partitions into <= 3 classes: 3281
polynomial model vs. direct definition of F_pi at exact rational points: 16405 checks passed
partitions by class sizes: {(9, 0, 0): 1, (8, 1, 0): 9, (7, 2, 0): 36, (7, 1, 1): 36, (6, 3, 0): 84, (6, 2, 1): 252, (5, 4, 0): 126, (5, 3, 1): 504, (5, 2, 2): 378, (4, 4, 1): 315, (4, 3, 2): 1260, (3, 3, 3): 280}
degrees of the tested polynomials (kind, degree) -> count: {('balanced', 5): 34, ('balanced', 6): 244, ('unbalanced', 6): 18, ('unbalanced', 7): 1629, ('unbalanced', 8): 1098, ('unbalanced', 9): 256}
polynomials with a repeated factor (non-squarefree): 0
Bernstein certificates: #pieces -> #polynomials: {1: 3279}
Bernstein certificates: max subdivision depth -> #polynomials: {0: 3279}
labelled maps by class sizes: {(9, 0, 0): 3, (8, 1, 0): 54, (7, 2, 0): 216, (7, 1, 1): 216, (6, 3, 0): 504, (6, 2, 1): 1512, (5, 4, 0): 756, (5, 3, 1): 3024, (5, 2, 2): 2268, (4, 4, 1): 1890, (4, 3, 2): 7560, (3, 3, 3): 1680}
every labelled map's polynomial recomputed directly and matched to its certified partition polynomial: True

TALLY over all 3^9 = 19683 maps:
   balanced     IDENTICALLY_ZERO         12
   balanced     STRICT                 1668
   unbalanced   STRICT                18003
maps with F_pi == F_R identically: 12 ; their partitions: ['{L11,L12,L13 | L21,L22,L23 | L31,L32,L33}', '{L11,L21,L31 | L12,L22,L32 | L13,L23,L33}']
the identically-zero maps are exactly the 12 row/column labellings: True
CLAIM 3 (all real points of the closed cone): PROVED
   12 ties, 1668 strict balanced, 18003 strict unbalanced, total strict = 19671 (claimed 19671)

Closest balanced competitors: relative gap d_pi(t)/f_R(t) at the two ends and at 3 interior points
   min rel gap 1.509e-06  {L11,L21,L31 | L12,L32,L33 | L13,L22,L23}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['2.525e-03', '1.673e-03', '8.205e-04', '4.011e-04', '1.509e-06']
   min rel gap 1.980e-06  {L11,L12,L21 | L13,L22,L23 | L31,L32,L33}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['1.980e-06', '1.325e-03', '2.467e-03', '2.971e-03', '3.419e-03']
   min rel gap 7.280e-03  {L11,L21,L23 | L12,L32,L33 | L13,L22,L31}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['1.582e-02', '1.266e-02', '9.795e-03', '8.480e-03', '7.280e-03']
   min rel gap 7.319e-03  {L11,L13,L31 | L12,L32,L33 | L21,L22,L23}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['1.347e-02', '1.119e-02', '9.132e-03', '8.184e-03', '7.319e-03']
   min rel gap 8.728e-03  {L11,L12,L21 | L13,L23,L33 | L22,L31,L32}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['8.728e-03', '1.054e-02', '1.221e-02', '1.298e-02', '1.369e-02']
   min rel gap 9.088e-03  {L11,L12,L21 | L13,L22,L31 | L23,L32,L33}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['9.088e-03', '1.173e-02', '1.417e-02', '1.530e-02', '1.635e-02']
   min rel gap 1.510e-02  {L11,L21,L23 | L12,L13,L22 | L31,L32,L33}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['2.127e-02', '1.892e-02', '1.685e-02', '1.593e-02', '1.510e-02']
   min rel gap 1.705e-02  {L11,L21,L31 | L12,L13,L22 | L23,L32,L33}  rel gaps at t=['-247/50', '-3', '-1', '0', '24/25']: ['1.705e-02', '1.834e-02', '1.958e-02', '2.018e-02', '2.075e-02']
Closest unbalanced maps (sufficient-condition margin h_pi/f_R at the same points):
   min margin 1.741  {L11,L12,L31 | L13,L21,L23,L32 | L22,L33}  sizes [3, 4, 2]
   min margin 1.770  {L11,L12,L23 | L13,L21,L31,L32 | L22,L33}  sizes [3, 4, 2]
   min margin 1.795  {L11,L23,L31 | L12,L13,L21,L32 | L22,L33}  sizes [3, 4, 2]

Universal bound for ALL unbalanced maps at once:
   M7(t) = product of the seven smallest l_i (all but L22, L33; the order of the nine values is
   constant on the cone).  For s >= 2/5 every VALUE L_i = s*l_i(t) is > 1.  An unbalanced map has a
   class k with n_k <= 2; its term prod_{i not in A_k} L_i is a product of >= 7 values, each > 1,
   hence >= the product of the seven smallest values = s^7 M7(t).  So F_pi >= s^7 M7(t), and for
   s >= 1 this is >= s^6 M7(t).
   M7(t) - f_R(t) > 0 on I:  Sturm True, Bernstein True (1 piece(s))  => F_pi > s^6 f_R = F_R for s >= 1
   slack: (2/5)*M7(t) - f_R(t) > 0 on I: Sturm True, Bernstein True  (so for unbalanced maps s >= 1 could
          be weakened to s >= 2/5: F_pi >= s^7 M7 = s^6 * s*M7 >= s^6 * (2/5) M7 > s^6 f_R)
   (1/3)*M7(t) - f_R(t) > 0 on I: False (nonpositive at an endpoint)

runtime: 4.0 s
```

## `python3 claim3_attacks.py 200`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 15.4 s)

```text
==============================================================================
(A) crossing ratios outside the cone, balanced maps
==============================================================================
non-special balanced partitions: 278; total number of distinct real roots of all d_pi: 1378
roots inside the closed cone interval [-4.94, 0.96]: 0 (must be 0)

Nearest crossings on the LEFT (below -4.94):
   root in (-4942646434711/1000000000000, -494264643471/100000000000]  i.e. (-4.942646434711, -4.942646434710]   map {L11,L12,L21 | L13,L22,L23 | L31,L32,L33}
        sign d_pi at bracket ends: -1 , +1
   root in (-1003816082729/100000000000, -10038160827289/1000000000000]  i.e. (-10.038160827290, -10.038160827289]   map {L11,L12,L21 | L13,L22,L31 | L23,L32,L33}
        sign d_pi at bracket ends: -1 , +1
   root in (-177955960963/15625000000, -11389181501631/1000000000000]  i.e. (-11.389181501632, -11.389181501631]   map {L11,L12,L21 | L13,L23,L33 | L22,L31,L32}
        sign d_pi at bracket ends: -1 , +1
   root in (-13000000000001/1000000000000, -12999999999999/1000000000000]  i.e. (-13.000000000001, -12.999999999999]   map {L11,L23,L31 | L12,L22,L32 | L13,L21,L33}
        sign d_pi at bracket ends: -1 , +1
   root in (-2897461144397/200000000000, -113182075953/7812500000]  i.e. (-14.487305721985, -14.487305721984]   map {L11,L12,L23 | L13,L21,L33 | L22,L31,L32}
        sign d_pi at bracket ends: -1 , +1
   FIRST tie on this side: map {L11,L12,L21 | L13,L22,L23 | L31,L32,L33}
        d_pi(t) = F_pi - F_R over s^6, integer coefficients low->high: [10822487815440, 2376150222360, 32500476240, -1074578400, -2888160, 8520]
        primitive part: [90187398462, 19801251853, 270837302, -8954820, -24068, 71]
        crossing ratio t* in (-4942646434710660576129046939394/10^30, -4942646434710660576129046939393/10^30]
        rational-root test: best approximation with denominator <= |lead| is -173/35; d_pi there == 0: False
        distance of the cone bound -247/50 to the crossing: about 0.002646

Nearest crossings on the RIGHT (above 0.96):
   root in (240909090909/250000000000, 963636363637/1000000000000]  i.e. (0.963636363636, 0.963636363637]   map {L11,L21,L31 | L12,L32,L33 | L13,L22,L23}
        sign d_pi at bracket ends: +1 , -1
   root in (1936347163663/250000000000, 7745388654653/1000000000000]  i.e. (7.745388654652, 7.745388654653]   map {L11,L21,L23 | L12,L32,L33 | L13,L22,L31}
        sign d_pi at bracket ends: +1 , -1
   root in (1342239842861/125000000000, 10737918742889/1000000000000]  i.e. (10.737918742888, 10.737918742889]   map {L11,L13,L31 | L12,L32,L33 | L21,L22,L23}
        sign d_pi at bracket ends: +1 , -1
   root in (16576923076923/500000000000, 33153846153847/1000000000000]  i.e. (33.153846153846, 33.153846153847]   map {L11,L21,L23 | L12,L13,L22 | L31,L32,L33}
        sign d_pi at bracket ends: +1 , -1
   root in (8791401553531/250000000000, 281324849713/8000000000]  i.e. (35.165606214124, 35.165606214125]   map {L11,L21,L23 | L12,L22,L32 | L13,L31,L33}
        sign d_pi at bracket ends: +1 , -1
   FIRST tie on this side: map {L11,L21,L31 | L12,L32,L33 | L13,L22,L23}
        d_pi(t) = F_pi - F_R over s^6, integer coefficients low->high: [1461269435472, -1438719480336, -80164099524, -485495100, 8535876, 38940]
        primitive part: [121772452956, -119893290028, -6680341627, -40457925, 711323, 3245]
        crossing ratio t* in (963636363636363636363636363636/10^30, 963636363636363636363636363637/10^30]
        rational-root test: best approximation with denominator <= |lead| is 53/55; d_pi there == 0: True
        distance of the cone bound 24/25 to the crossing: about 0.003636

CLOSED FORMS (verified as exact polynomial identities):
   left : d_pi = -120 * l31*l32*l33 * (t^2 - 548 t - 2733)   [F_pi - F_R = r3*(L21-L13)*(L11*L12 - L22*L23)]
          t_- = 274 - sqrt(77809) (irrational: 77809 is not a square; isqrt = 278) -> no integer point on the tie ray
   right: d_pi = l11*l21*l31 * (396 + 6 t) * (106 - 110 t)      [F_pi - F_K = c1*(L33-L22)*(L12*L32 - L13*L23)]
          t_+ = 53/55 exactly (RATIONAL): on the ray (s,u) = (55j, 53j) a third box ties R and K;
          e.g. (55,53): L12*L32 = 50480976, L13*L23 = 50480976 (equal: True) -> these four values cannot be distinct primes
          at (55,53) the minimum over all partitions is attained by 3 partitions: ['{L11,L12,L13 | L21,L22,L23 | L31,L32,L33}', '{L11,L21,L31 | L12,L22,L32 | L13,L23,L33}', '{L11,L21,L31 | L12,L32,L33 | L13,L22,L23}']

=> all non-special balanced maps are strictly worse than R exactly for t in the open interval
   (t_-, t_+) with  t_- in (-4942646434711/1000000000000, -494264643471/100000000000]  and  t_+ in (240909090909/250000000000, 963636363637/1000000000000].
   re-proof (Sturm+Bernstein) that all 278 d_pi > 0 on [-4942646434709/1000000000000, 240909090909/250000000000]: failures = 0
   maps failing positivity when the interval is enlarged to the outer bracket ends: [('left', '{L11,L12,L21 | L13,L22,L23 | L31,L32,L33}'), ('right', '{L11,L21,L31 | L12,L32,L33 | L13,L22,L23}')]
   unbalanced maps on the larger interval [-5, 1] (universal bound M7 > f_R, s >= 1): Sturm True, Bernstein True
   => for s >= 1 the FULL Claim 3 holds exactly for t in (t_-, t_+); the closed cone [-4.94, 0.96] is inside.

==============================================================================
(B) integer points on the boundary rays of the cone
==============================================================================
left ray 100u = -494s  <=> (s,u) = (50j, -247j);  right ray 100u = 96s <=> (s,u) = (25j, 24j)
   left  (s,u)=(50,-247): minimum attained exactly by R and K: True ; (second-min)/min = 1.979861e-06
   left  (s,u)=(100,-494): minimum attained exactly by R and K: True ; (second-min)/min = 1.979861e-06
   left  (s,u)=(150,-741): minimum attained exactly by R and K: True ; (second-min)/min = 1.979861e-06
   left  (s,u)=(350,-1729): minimum attained exactly by R and K: True ; (second-min)/min = 1.979861e-06
   left  (s,u)=(50000,-247000): minimum attained exactly by R and K: True ; (second-min)/min = 1.979861e-06
   right (s,u)=(25,24): minimum attained exactly by R and K: True ; (second-min)/min = 1.509096e-06
   right (s,u)=(50,48): minimum attained exactly by R and K: True ; (second-min)/min = 1.509096e-06
   right (s,u)=(75,72): minimum attained exactly by R and K: True ; (second-min)/min = 1.509096e-06
   right (s,u)=(175,168): minimum attained exactly by R and K: True ; (second-min)/min = 1.509096e-06
   right (s,u)=(25000,24000): minimum attained exactly by R and K: True ; (second-min)/min = 1.509096e-06
   values at (50,-247): [53777, 13603, 4597, 5597, 77795, 9403, 11653, 3297, 96113] ; even values: 0 ; multiples of 5: 1
   values at (25,24): [35591, 6949, 2151, 2651, 48485, 4849, 5974, 1501, 58529] ; even values: 1 ; multiples of 5: 1
   (for j > 1 all nine values are divisible by j; for j = 1 some value is composite: no family member on the boundary)

==============================================================================
(C) exact rational sampling of the real cone (all 3281 partitions per point)
==============================================================================
points tested: 1981 (each: all 3281 partitions, exact integers) in 2.6 s
points where the minimum is NOT attained exactly by {R, K}: 0 []
smallest relative gap (second-min - min)/min seen: 1.509e-06 at s=1, t=24/25

==============================================================================
(D) exhaustive check at all integer points of the cone with s <= 200
==============================================================================
integer points checked: 118596 ; violations: 0 ; time 5.9 s
smallest relative gap (second-min - min)/min: 1.509e-06 at (s,u) = (25,24)

==============================================================================
(E) is s >= 1 needed?  behaviour for 0 < s < 1
==============================================================================
[float exploration] largest grid value s < 1 at which some unbalanced map beats R: s ~ 0.1400, t = 24/25, map {L11,L21,L31 | L12,L13,L23,L32 | L22,L33}
   EXACT check at s = 7/50, t = 24/25: F_pi - F_R = -27195855358675929221728233965625000 * (1/Q^9)  -> F_pi < F_R: True
   at that point the overall minimum is attained by: ['{L11,L21,L31 | L12,L13,L23,L32 | L22,L33}']
   exact: s = 1/2   : max over 5 test ratios t of #partitions strictly better than R = 0
   exact: s = 2/5   : max over 5 test ratios t of #partitions strictly better than R = 0
   exact: s = 1/3   : max over 5 test ratios t of #partitions strictly better than R = 0
   exact: s = 1/4   : max over 5 test ratios t of #partitions strictly better than R = 0
   exact: s = 1/8   : max over 5 test ratios t of #partitions strictly better than R = 2
   exact: s = 1/100 : max over 5 test ratios t of #partitions strictly better than R = 8
   => the real-variable Claim 3 genuinely needs a lower bound on s; s >= 1 is (more than) enough,
      cf. the proof that s >= 2/5 suffices for all unbalanced maps in claim3_real_minimality.py.

==============================================================================
(F) does R = K (as multisets) ever happen in the cone?
==============================================================================
e1(R) - e1(K) = -12 s (3u + 8s)(2u - 115s)  [see claims_1_2_5.py]; with e2, e3 equal this means
R = K as multisets exactly on the rays 3u = -8s (t = -8/3, INSIDE the cone) and 2u = 115s (outside).
   (s,u)=(3,-8): values [3629, 823, 269, 329, 5111, 571, 706, 191, 6251]
        sorted row products    [803413423, 842922346, 960147349]
        sorted column products [803413423, 842922346, 960147349]   equal multisets: True
        L11*L13 == L22*L32: True ; minimum over all partitions attained exactly by the maps R,K: True
   (s,u)=(6,-16): values [7258, 1646, 538, 658, 10222, 1142, 1412, 382, 12502]
        sorted row products    [6427307384, 6743378768, 7681178792]
        sorted column products [6427307384, 6743378768, 7681178792]   equal multisets: True
        L11*L13 == L22*L32: True ; minimum over all partitions attained exactly by the maps R,K: True
   (s,u)=(3000,-8000): values [3629000, 823000, 269000, 329000, 5111000, 571000, 706000, 191000, 6251000]
        sorted row products    [803413423000000000, 842922346000000000, 960147349000000000]
        sorted column products [803413423000000000, 842922346000000000, 960147349000000000]   equal multisets: True
        L11*L13 == L22*L32: True ; minimum over all partitions attained exactly by the maps R,K: True
   On this ray the two minimal MAPS give one and the same box, so a real-variable statement
   'exactly two minimal boxes' would be false there; for the integer theorem this is harmless:
   integer points on the ray are (3j, -8j): all values divisible by j, and for j = 1 the point
   (3,-8) has s odd, so L31 = 238 s + u is even (= 706).  No family member lies on the ray.
   (Also forced by unique factorisation: L11*L13 = L22*L32 is impossible for 4 distinct primes.)

total runtime: 15.3 s
```

## `python3 claim6_member.py 3000`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 1.1 s)

```text
self-test: sieve == trial division == Miller-Rabin for all integers <= 300000: True
==============================================================================
CLAIM 6: the member (s,u) = (282,-275)
==============================================================================
in cone: True   (-494*282 = -139308 <= 100*u = -27500 <= 96*282 = 27072)
   L11 =  369269   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L12 =   77839   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L13 =   24809   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L21 =   30449   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L22 =  511439   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L23 =   54151   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L31 =   66841   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L32 =   17477   prime (trial division): True   prime (Miller-Rabin cross-check): True
   L33 =  621461   prime (trial division): True   prime (Miller-Rabin cross-check): True
all nine prime: True ; pairwise distinct: True
n = 436562491500608696898589560250102453026438043
claimed n matches: True   (number of digits: 45)
row box    R = (713098228104019, 725978408549377, 843283023716761)   matches claim: True
column box K = (695757627910117, 751551633713821, 834890692964299)   matches claim: True
half-surface(R) = 1731242814295558728543286416519
half-surface(K) = 1731242814295558728543286416519
both equal the claimed minimum 1731242814295558728543286416519: True

Full enumeration of all factorisations n = a*b*c (a <= b <= c) through the 512 divisors of n:
   number of 3-boxes of volume n: 3281 (expected (3^9+3)/6 = 3281)
   number of distinct half-surface values: 3280
   minimum half-surface: 1731242814295558728543286416519   == claimed: True
   boxes attaining it (2): [(695757627910117, 751551633713821, 834890692964299), (713098228104019, 725978408549377, 843283023716761)]
   == {R, K} exactly: True ;  R != K: True
   next smallest half-surface: 1732645193080598213458106555247   == claimed: True
   boxes attaining the next value: [(687083599966801, 751551633713821, 845430698868583)]
   relative gap (next - min)/min = 8.100416e-04
   cross-check via all 3^9 = 19683 labelled maps: min True, minimal boxes True, next True, #boxes 3281
   the runner-up box is the partition {L11,L21,L31 | L12,L32,L33 | L13,L22,L23}

==============================================================================
Search: all integer points of the cone with s <= 320 and nine prime values
==============================================================================
integer points of the cone with 1 <= s <= 320 scanned: 303030  (0.1 s)
members found: 1
   (s,u) = ( 282,  -275)  t = u/s = -0.97518  n = 436562491500608696898589560250102453026438043
smallest volume among them: (s,u) = (282,-275), n = 436562491500608696898589560250102453026438043
   is (282,-275): True
independent rescan (no sieve, no multiprocessing, trial division): 303030 points, members [(282, -275)]  (0.3 s)

Is s <= 320 enough to decide 'smallest volume in the whole family'?
   n(s, t s) = s^9 P(t), P = product of the nine l_i (degree 9).  P'(t) > 0 on [-4.94, 0.96]:
      Sturm True, Bernstein True  => min over the cone interval is P(-494/100)
   P(-494/100) = 10168292333258312384811279572794793139/390625000000000  (~2.603083e+22)
   smallest integer S1 with S1^9 * P(-494/100) > n(282,-275): S1 = 295
      check: 295^9*Pmin > n0: True ; 294^9*Pmin > n0: False
   => every point of the cone with s >= 295 has volume > n(282,-275); a complete search of
      s <= 294 already decides minimality, so s <= 320 is (more than) enough.
   members with s <= 320 and volume < n(282,-275): []
   => (282,-275) has the smallest volume in the whole family: True

==============================================================================
Extended search s <= 3000 (information; plain scan, no congruence shortcuts)
==============================================================================
integer points scanned: 26558940 ; members found: 6  (0.3 s)
the 12 members of smallest volume:
   (s,u) = (  282,   -275)  n = 436562491500608696898589560250102453026438043
   (s,u) = (  408,  -1913)  n = 8385873683519602661180657913824696850624312997
   (s,u) = ( 1896,  -8345)  n = 8745681421589217017397603671263443661906322153349349
   (s,u) = ( 2364,  -2959)  n = 87059088997342613949863341232787103453987818845710571
   (s,u) = ( 2532,  -4475)  n = 154007484732326376842407136700663408284021349853080343
   (s,u) = ( 2688,   2497)  n = 333354001495224415744860469370016695252911096572109987
congruences predicted by Claim 5 analysis: all members have s = 0 mod 6 and u odd, 3 !| u: True
members with |t - (-8/3)| = 0 (on the R=K ray): 0 ; on the cone boundary: 0
brute-force check of the theorem on all 6 members (full enumeration of the 3281 boxes each): violations = 0  (0.0 s)
smallest relative gap between minimum and runner-up among members: 1.440e-05 at (s,u) = (2688,2497)

total runtime: 1.0 s
```

## `python3 family_survey.py 200000`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 42.6 s)

```text
integer points with nine prime values, s <= 200000, -5.5 <= u/s <= 1.2: 2522   (41.5 s)
   in the cone (= members of the family): 2219 ; in the sliver between the cone and the true tie rays: 4 ; beyond the tie rays: 299
cross-check with the plain sieve scan for s <= 3000 (26558940 points): plain scan members [(282, -275), (408, -1913), (1896, -8345), (2364, -2959), (2532, -4475), (2688, 2497)] ; identical: True  (0.3 s)
members in order of volume (first 20):
   (s,u) = (   282,    -275)   u/s = -0.97518   n ~ 4.365625e+44
   (s,u) = (   408,   -1913)   u/s = -4.68873   n ~ 8.385874e+45
   (s,u) = (  1896,   -8345)   u/s = -4.40137   n ~ 8.745681e+51
   (s,u) = (  2364,   -2959)   u/s = -1.25169   n ~ 8.705909e+52
   (s,u) = (  2532,   -4475)   u/s = -1.76738   n ~ 1.540075e+53
   (s,u) = (  2688,    2497)   u/s = +0.92894   n ~ 3.333540e+53
   (s,u) = (  3498,   -1685)   u/s = -0.48170   n ~ 3.170200e+54
   (s,u) = (  3816,   -7645)   u/s = -2.00341   n ~ 6.042397e+54
   (s,u) = (  4284,  -11099)   u/s = -2.59080   n ~ 1.617506e+55
   (s,u) = (  4284,    1985)   u/s = +0.46335   n ~ 2.128993e+55
   (s,u) = (  4674,   -4489)   u/s = -0.96042   n ~ 4.126440e+55
   (s,u) = (  4788,   -9845)   u/s = -2.05618   n ~ 4.633932e+55
   (s,u) = (  5586,  -19591)   u/s = -3.50716   n ~ 1.607620e+56
   (s,u) = (  5916,  -12025)   u/s = -2.03262   n ~ 3.117353e+56
   (s,u) = (  6216,   -6445)   u/s = -1.03684   n ~ 5.333414e+56
   (s,u) = (  7656,  -10075)   u/s = -1.31596   n ~ 3.392082e+57
   (s,u) = (  7932,  -21967)   u/s = -2.76942   n ~ 4.064660e+57
   (s,u) = (  8106,  -26225)   u/s = -3.23526   n ~ 4.716264e+57
   (s,u) = (  8154,  -12265)   u/s = -1.50417   n ~ 5.878976e+57
   (s,u) = (  8178,    6935)   u/s = +0.84801   n ~ 7.396482e+57
smallest-volume member: (282,-275)
number of members with s <= [1000, 10000, 100000, 200000]: [2, 25, 819, 2219]
all members satisfy s = 0 mod 6, u odd, 3 !| u (forced by p = 2, 3, cf. Claim 5): True
range of u/s among members: [-4.93758, 0.95558]  (cone: [-4.94, 0.96])
members on the cone boundary: 0 ; on the ray 3u = -8s (R = K): 0
integer theorem brute-forced on all 2219 members (3281 boxes each): violations = 0  (0.6 s)
smallest relative gap (runner-up - min)/min among members: 3.344e-06 at (s,u) = (54726,52295)

Prime points OUTSIDE the stated cone (same nine forms):
   sliver (t_- < u/s < -4.94 or 0.96 < u/s < 53/55): 4 points; exactly two minimal boxes R,K for 4 of them
        (s,u) = (71538,68777)  u/s = +0.961405  two minimal boxes R,K: True
        (s,u) = (120846,116405)  u/s = +0.963251  two minimal boxes R,K: True
        (s,u) = (139278,133855)  u/s = +0.961063  two minimal boxes R,K: True
        (s,u) = (144354,-713129)  u/s = -4.940140  two minimal boxes R,K: True
   beyond the tie rays (u/s < t_- or u/s > 53/55, within [-5.5, 1.2]): 299 points;
        exactly two minimal boxes R,K: 0 ; R or K among the minimal boxes: 0 ; number of minimal boxes: [1]
        (s,u) = (5544,-28865)  u/s = -5.206530  #minimal boxes = 1, R or K minimal: False
        (s,u) = (5892,-30217)  u/s = -5.128479  #minimal boxes = 1, R or K minimal: False
        (s,u) = (7968,-40535)  u/s = -5.087224  #minimal boxes = 1, R or K minimal: False
        (s,u) = (8274,-41459)  u/s = -5.010757  #minimal boxes = 1, R or K minimal: False
        (s,u) = (9042,10253)  u/s = +1.133931  #minimal boxes = 1, R or K minimal: False
        (s,u) = (10074,-53999)  u/s = -5.360234  #minimal boxes = 1, R or K minimal: False
   => outside the tie rays the conclusion of the theorem FAILS at every prime point found: the cone
      hypothesis is essential (not vacuous), and its bounds are within 0.004 of the true tie ratios.
total runtime 42.5 s
```

## `python3 claim7_published.py`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 0.1 s)

```text
==============================================================================
Self-test of the enumerator against naive loops (all n <= 3000, k = 2, 3, 4)
==============================================================================
enumerators agree on all cases; total boxes compared: 60826  (0.1 s)
half_surface((a,b,c)) == ab+bc+ca: ok

==============================================================================
CLAIM 7: published examples
==============================================================================
n0 = 3232819590
   factorisation: 2 * 3 * 5 * 7^3 * 11 * 13^4 ; number of divisors: 320 ; number of 3-boxes: 2028
   minimum half-surface: 6644911 ; attained by 2 box(es): [(1183, 1617, 1690), (1274, 1365, 1859)]
   next smallest half-surface: 6670937  attained by [(1183, 1470, 1859)] ; relative gap 3.917e-03
   claimed minimal boxes [(1183, 1617, 1690), (1274, 1365, 1859)] : EXACTLY these are minimal: True
   claimed minimum 6644911 matches: True
   (0.00 s)

n1 = 31675202790
   factorisation: 2 * 3 * 5 * 7^3 * 11 * 23^4 ; number of divisors: 320 ; number of 3-boxes: 2028
   minimum half-surface: 30286837 ; attained by 2 box(es): [(2645, 3381, 3542), (2695, 3174, 3703)]
   next smallest half-surface: 30323867  attained by [(2645, 3234, 3703)] ; relative gap 1.223e-03
   claimed minimal boxes [(2645, 3381, 3542), (2695, 3174, 3703)] : EXACTLY these are minimal: True
   claimed minimum 30286837 matches: True
   claimed next value 30323867 matches: True
   (0.00 s)

N = 443*631*1103*1601*2309*2707*3499*5171*6299 ; all nine factors prime: True
N = 351643186705871067273690732127
   factorisation: 443 * 631 * 1103 * 1601 * 2309 * 2707 * 3499 * 5171 * 6299 ; number of divisors: 512 ; number of 3-boxes: 3281
   minimum half-surface: 150136331390474545767 ; attained by 2 box(es): [(6178894597, 7534038409, 7553767099), (6363445069, 6894260689, 8015344747)]
   next smallest half-surface: 151298165698710602831  attained by [(6178894597, 6443165213, 8832673007)] ; relative gap 7.739e-03
   (0.00 s)
   N has more than one minimal 3-box: True (number of minimal boxes = 2)
      box (6178894597, 7534038409, 7553767099) = 1103*1601*3499 x 631*2309*5171 x 443*2707*6299
      box (6363445069, 6894260689, 8015344747) = 631*1601*6299 x 1103*2309*2707 x 443*3499*5171

CLAIM 7 summary: n0 True, n1 True, N more than one minimal box: True
```

## `python3 claim8_lifting.py 30000 20000 12000`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 14.5 s)

```text
==============================================================================
CLAIM 8: lifting lemma -- exhaustive test and audit of the proof steps
==============================================================================
k = 2, 1 <= n <= 30000, all primes T !| n with T <= 2*floor(n^(1/k)) + 12:
   (n,T) pairs with T^k > n: 689129 ; with T^k < n: 797460 ; (k+1)-boxes enumerated: 47743316  (9.4 s)
   violations of a proof step (P1..P5) on any box: 0 []
   (i)  COUNTEREXAMPLES with T^k > n: 0 []
   (ii) below the threshold: conclusion FAILS for 152059 pairs, still holds for 645401 pairs
        e.g. n = 27, T = 2 (T^k = 4 < n): minimal 3-boxes of T*n = [(3, 3, 6)] (half-surface 45),
             but lifted boxes = [(2, 3, 9)] (half-surface 51)
        e.g. n = 32, T = 3 (T^k = 9 < n): minimal 3-boxes of T*n = [(4, 4, 6)] (half-surface 64),
             but lifted boxes = [(3, 4, 8)] (half-surface 68)
        e.g. n = 40, T = 3 (T^k = 9 < n): minimal 3-boxes of T*n = [(4, 5, 6)] (half-surface 74),
             but lifted boxes = [(3, 5, 8)] (half-surface 79)
        e.g. n = 45, T = 2 (T^k = 4 < n): minimal 3-boxes of T*n = [(3, 5, 6)] (half-surface 63),
             but lifted boxes = [(2, 5, 9)] (half-surface 73)
        largest ratio T^k/n among failures: 9409/19208 ~ 0.4898 at n = 19208, T = 97
        failures where a non-lifted box is strictly better: 152059 ; where it only ties: 0
   refined hypothesis T^k > n/p_min(n) (what the proof really uses): failures = 0

k = 3, 1 <= n <= 20000, all primes T !| n with T <= 2*floor(n^(1/k)) + 12:
   (n,T) pairs with T^k > n: 146981 ; with T^k < n: 123610 ; (k+1)-boxes enumerated: 12002916  (2.4 s)
   violations of a proof step (P1..P5) on any box: 0 []
   (i)  COUNTEREXAMPLES with T^k > n: 0 []
   (ii) below the threshold: conclusion FAILS for 8164 pairs, still holds for 115446 pairs
        e.g. n = 81, T = 2 (T^k = 8 < n): minimal 4-boxes of T*n = [(3, 3, 3, 6)] (half-surface 189),
             but lifted boxes = [(2, 3, 3, 9)] (half-surface 207)
        e.g. n = 128, T = 3 (T^k = 27 < n): minimal 4-boxes of T*n = [(4, 4, 4, 6)] (half-surface 352),
             but lifted boxes = [(3, 4, 4, 8)] (half-surface 368)
        e.g. n = 135, T = 2 (T^k = 8 < n): minimal 4-boxes of T*n = [(3, 3, 5, 6)] (half-surface 279),
             but lifted boxes = [(2, 3, 5, 9)] (half-surface 309)
        e.g. n = 160, T = 3 (T^k = 27 < n): minimal 4-boxes of T*n = [(4, 4, 5, 6)] (half-surface 416),
             but lifted boxes = [(3, 4, 5, 8)] (half-surface 436)
        largest ratio T^k/n among failures: 2197/5488 ~ 0.4003 at n = 5488, T = 13
        failures where a non-lifted box is strictly better: 8164 ; where it only ties: 0
   refined hypothesis T^k > n/p_min(n) (what the proof really uses): failures = 0

k = 4, 1 <= n <= 12000, all primes T !| n with T <= 2*floor(n^(1/k)) + 12:
   (n,T) pairs with T^k > n: 64382 ; with T^k < n: 31266 ; (k+1)-boxes enumerated: 4133355  (1.0 s)
   violations of a proof step (P1..P5) on any box: 0 []
   (i)  COUNTEREXAMPLES with T^k > n: 0 []
   (ii) below the threshold: conclusion FAILS for 583 pairs, still holds for 30683 pairs
        e.g. n = 243, T = 2 (T^k = 16 < n): minimal 5-boxes of T*n = [(3, 3, 3, 3, 6)] (half-surface 729),
             but lifted boxes = [(2, 3, 3, 3, 9)] (half-surface 783)
        e.g. n = 405, T = 2 (T^k = 16 < n): minimal 5-boxes of T*n = [(3, 3, 3, 5, 6)] (half-surface 1107),
             but lifted boxes = [(2, 3, 3, 5, 9)] (half-surface 1197)
        e.g. n = 512, T = 3 (T^k = 81 < n): minimal 5-boxes of T*n = [(4, 4, 4, 4, 6)] (half-surface 1792),
             but lifted boxes = [(3, 4, 4, 4, 8)] (half-surface 1856)
        e.g. n = 567, T = 2 (T^k = 16 < n): minimal 5-boxes of T*n = [(3, 3, 3, 6, 7)] (half-surface 1485),
             but lifted boxes = [(2, 3, 3, 7, 9)] (half-surface 1611)
        largest ratio T^k/n among failures: 2401/8192 ~ 0.2931 at n = 8192, T = 7
        failures where a non-lifted box is strictly better: 583 ; where it only ties: 0
   refined hypothesis T^k > n/p_min(n) (what the proof really uses): failures = 0

TOTAL counterexamples with T^k > n: 0 ; proof-step violations: 0 ; runtime 13.0 s

==============================================================================
Application of the lemma to the member n = n(282,-275) (9 primes), k = 3 -> 4 -> 5
==============================================================================
3-boxes of n: 3281, minimal: [(695757627910117, 751551633713821, 834890692964299), (713098228104019, 725978408549377, 843283023716761)]  (== {R,K}: True)
floor(n^(1/3)) = 758604602233381 ; smallest prime factor of n = 17477 ; floor((n/p_min)^(1/3)) = 29232088468573
   T = 10007 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: False -> minimal 4-boxes of T*n: 1, equal to the two lifted boxes: False   [43947 boxes, 0.0 s]
        minimal 4-box(es) instead: [(48373902779, 188858568091, 20366662781263, 23479163842843)]
   T = 1000000007 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: False -> minimal 4-boxes of T*n: 1, equal to the two lifted boxes: False   [43947 boxes, 0.0 s]
        minimal 4-box(es) instead: [(317839392379, 77839000544873, 110210368368959, 160110198391217)]
   T = 1000000000039 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: False -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.0 s]
   T = 10000000000037 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: False -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.1 s]
   T = 20000000000021 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: False -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.1 s]
   T = 29232088468699 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: True  -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.1 s]
   T = 100000000000031 (prime by trial division: True), T^3 > n: False T^3 > n/p_min: True  -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.1 s]
   T = 758604602233397 (prime by trial division: True), T^3 > n: True  T^3 > n/p_min: True  -> minimal 4-boxes of T*n: 2, equal to the two lifted boxes: True   [43947 boxes, 0.3 s]
   second lift with T2 = 758604602233421 (T2^4 > T1*n: True): minimal 5-boxes of T2*T1*n: 2, equal to lifted: True   [422005 boxes, 0.4 s]
```

## `python3 heuristic_density.py`
(run in `<PROJECT>/research/boxlines/audit/independent_recheck`; exit status 0; wall time 1.1 s)

```text
[FLOAT EXPLORATION -- not a proof]
singular series S (primes up to 10^6) ~ 2726.82
   p= 2: distinct zero lines 2, admissible pairs 1 of 4, beta_p = 128.0000
   p= 3: distinct zero lines 3, admissible pairs 2 of 9, beta_p = 8.5430
   p= 5: distinct zero lines 4, admissible pairs 8 of 25, beta_p = 2.3842
   p= 7: distinct zero lines 5, admissible pairs 18 of 49, beta_p = 1.4709
   p=11: distinct zero lines 9, admissible pairs 30 of 121, beta_p = 0.5846
   p=13: distinct zero lines 4, admissible pairs 120 of 169, beta_p = 1.4593
X =    1000: predicted S*I(X) ~      1.6   observed (family_survey.py) = 2
X =   10000: predicted S*I(X) ~     32.2   observed (family_survey.py) = 25
X =  100000: predicted S*I(X) ~    824.9   observed (family_survey.py) = 819
X =  200000: predicted S*I(X) ~   2276.3   observed (family_survey.py) = 2219
```

Total wall time of all commands: 81.5 s
