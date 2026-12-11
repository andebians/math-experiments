# Checks of "Experiments 001" (Jiajun Yuan, arXiv:2611.19908)

These are the files behind the numbers quoted in my reply of 10 December 2026.

## Provenance (corrected 11 December 2026)

The first version of this README said that everything here was written
independently of your code. That was wrong in two places, and this version
corrects it.

    ord_*.txt      These eight files are byte for byte the output of
                   code/construct_v2.py --box from your repository, one file
                   per box. The orderings are your construction's, not mine.
                   What I added is the length check (checkord2.py) and the
                   comparison with S(D) - c(D).

    hk.c           Not an independent implementation. I downloaded your
                   repository and wrote hk.c with code/heldkarp.c in front of
                   me: the DP over subsets, the uint16_t table, the loop over
                   set bits, the coordinate decoding, the L1 distance matrix
                   and the N <= 27 limit are your structure, re-typed with
                   different variable names. The printing is mine, and so
                   are the formula column (S, k, c), the MATCH verdict, and
                   the box name printed when a box exceeds the limit.
                   results_upto24.txt therefore records a re-computation with
                   this adaptation, not an independent one.

What is mine and independent of your code:

    path235.txt, verify235.py, hunt235.py
                   the 2 x 3 x 5 ordering, found by simulated annealing on the
                   length alone (no formula used), and its check against
                   (E1)-(E4).
    ordcount.py    brute-force enumeration of all optimal orderings.
    cmp2d.py, jiang.py
                   arithmetic comparisons of your formula with my
                   two-dimensional theorem and with Jiang's Theorem 3.1.

## Notational points so the checks can be read off directly

  S(D) = sum_i (N/d_i) * floor(d_i^2 / 2),  N = d_1...d_r
  U_r(D) = S(D) - #{d_i even} - #{i : mu_i = 1 and d_i odd},  mu_i = N/d_i

so U_2(D) is the bound of my note and U_r(D) the multiset bound.

## Exact optimum (Held-Karp DP, adapted from code/heldkarp.c -- see Provenance)

  hk.c                  exact DP over subsets for up to ~27 vertices.
  results_upto24.txt    the 47 boxes it computed, one line each:
                        <box>  N=<n>  DP=<exact optimum>  S=<..> k=<#even> c=<..>
                        pred=<S-c>  MATCH
                        "MATCH" means DP = S(D) - c(D).  All 47 lines match.
                        Three of the 47 are above 24 (5x5 at 25, 2x13 at 26,
                        3x9 at 27), so the file name is older than its
                        contents.  The file also carries 27 lines for the
                        boxes above the DP limit, each naming its box:
                        <box>  N=<n> too large (max 27)
  reproduce:  gcc -O2 -o hk hk.c && ./hk 2 3 4
  (uses about 2^N * N bytes, so it stops being practical past N ~ 27; gcc may
   print a harmless -Walloc-size warning, the allocation is guarded.)

  Boxes quoted in the reply: 2x3x4 -> 101 (line 69), 2x2x6 -> 114,
  2x3x3 -> 65, 2x2x2 -> 18, 2x2x2x3 -> 98.

## The row that cannot be reached by DP: 2 x 3 x 5

  path235.txt           an ordering of the 30 vertices, 1-based triples.
  verify235.py          re-reads it, checks it is a permutation, computes its
                        length, and checks it against your Theorem 10(a).
  hunt235.py            how it was found (simulated annealing on the length, no
                        use of any formula).  Only a witness, no completeness.

  reproduce:  python3 verify235.py
  output:
    k = 1  S = 142  U = 141  length = 141
    W(start),W(end) = 1 1   (Theorem 10a needs both == k = 1)
    all loss2 zero: True  max loss2: 0
    class changes: 0   Theorem 10a needs 2^(k-1)-1 = 0
    distinct classes used: 1 of 1

  So for this box the ordering is loss-free on all 29 steps, the endpoints have
  weight exactly k = 1, and it changes class 2^(k-1)-1 = 0 times: it satisfies
  (E1)-(E4) verbatim.  Consequently M(2x3x5) = U_3 = 141 and kappa_3 = 0, and
  the case is a genuine instance of your k = 1 branch, not a degenerate one.

## Orderings (output of your construction; lengths checked here)

  ord_*.txt             one ordering per file, in the same triple format,
                        exactly as printed by code/construct_v2.py --box.
                        They are not my constructions.
  checkord.py           takes a Python-literal file, checks permutation and length.
  checkord2.py          same, taking the compact "x"-separated files used here.
  reproduce:  python3 checkord2.py ord_2x3x4x5x6.txt 2,3,4,5,6
  output:     2x3x4x5x6 N=720 len=7002 pred=7002 perm=True OK

  Verified lengths (all equal to S - c, i.e. all tight):
    6x6        213      4x4x4       378     3x4x5       343
    7x7        335      5x5x5       899     2x3x4x5     805
    3x3x3x3    431      2x3x4x5x6  7002

## Counts of optimal orderings (the numbers in your Remark on (E1)-(E4))

  ordcount.py           brute force over all permutations, small boxes only.
  reproduce:  python3 ordcount.py
  output:     2x2 N=4 M=5 count=8
              2x3 N=6 M=12 count=8
              2x4 N=8 M=21 count=28
              3x3 N=9 M=23 count=464
              2x2x2 N=8 M=18 count=48

  The last four agree with the counts stated in your note (8, 28, 464, 48);
  orderings and their reverses are counted separately in both computations.

## Cross-check against my published results

  cmp2d.py              my kappa_2 formula against S(D) - c(D).
  reproduce:  python3 cmp2d.py
  output:     pairs checked: 39601 disagreements: 0
              (all 2 <= m,n <= 200)

  jiang.py              Jiang's Theorem 3.1 against S(D) - c(D), a,b >= 3.
  reproduce:  python3 jiang.py
  output:     pairs: 3364 mismatches: 0

  That second check is what makes me confident in the claim I made in my reply:
  Jiang's formula agrees with the corrected count for a,b >= 3, is right for
  2 x even ladders, and exceeds the optimum by exactly 1 for 2 x odd ladders.
