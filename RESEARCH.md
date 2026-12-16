# Research priorities and checks for experiments 001–014

AI-assisted assessment of 15 December 2026, recorded 16 December 2026. This is a dated research plan. The proposed extensions below have no independent proof review or priority claim. Use the current experiment files for theorem statements and verification scope.

## Manuscript drafts 2 · 16 December 2026

- [011 · Affine classification](experiments/011/) · [PDF](experiments/011/note.pdf) · [Lean](https://github.com/andebians/experiment-011-lean/tree/9c5ace4dd561a1ee8901f5a2208dc9e419a5057a)

  Lean verifies the affine step under explicit hypotheses and rules out the transversal matching over the field of seven elements. The group-to-incidence reduction remains a hand proof. Enumeration gives 14 and 21 row-preserving self-matchings and zero between the examples.
- [014 · Two-power reconstruction](experiments/014/) · [PDF](experiments/014/note.pdf) · [Lean](https://github.com/andebians/experiment-014-lean/tree/e3ae723fe799e0c56f5ed72724cd409b7538344a)

  Lean verifies the binary row bound used in Section 4.2. The application to cyclic factors and the reconstruction theorem remain hand proofs. The new check compares 1536 layer counts on a mixed-order kernel and tests sharp binary examples for k = 1 through 6.

For 014, use the least k with 2^k strictly larger than the maximum primary rank. The binary bound is known from [trade theory](https://arxiv.org/abs/1810.02296). Audit the application to the simultaneous splitting before claiming novelty.

Both directories contain editable sources, finite checks and recorded output. The original assessment below predates these manuscripts. Experiments 012 and 013 remain proposed directions.

## Progress on 16 December 2026

Four AI-assisted proof drafts are available for independent review. The general question of whether agreement for every pair implies simultaneous agreement remains open.

- **011** · [Exact affine classification](MARKERS.md). Check the recovery of marker matchings. The orbit counts agree with Burnside’s formula.
- **014** · [Bounded intersection criterion](FIXED-INTERSECTIONS.md). Audit the extraction of a complement bijection and the example where singleton tests fail.
- **012 + 014** · [Mixed graphs and cancellation](MIXED-GRAPHS.md). Check why two powers suffice on these families even for arbitrarily large cliques.
- **007** · [First height outside the box](HEIGHT-THRESHOLD.md). Formalize the equality cases while retaining the separate level-one cutoff.

[Marker checker](check_markers.py) · The latest checks cover all allowed marker sizes at primes 7, 11 and 13. The two other finite checks are embedded in the mixed-graph and height notes. These checks support individual calculations. The general proofs still require review.

For 013, cancellation in the mixed-graph note applies to any fixed list of exponents. Taking a direct product with the same group cannot repair a failed pair in the rotation example. Look for new actions instead.

## Original assessment of 15 December

**First investigate 011 and 014 together.** They ask how much information is lost by allowing a different relabelling for each power. A negative result for single powers and a positive result for two chosen powers could give a sharp answer in the same class of groups. **In parallel, seek a specialist reading of 008** and finish the presentation of 001.

## Public scorecards

The [author record](https://certxiv.org/authors/andreas-bernhard-66c5cc75) listed six articles on 15 December. Scores are version-specific automated assessments out of 100. A passing replay covers the submitted artifact only. Scientific priority below reflects a separate judgement of novelty, proof risk and potential contribution.

| Experiment | Article and version | AI score | Replay tier |
|---|---|---:|---|
| 001 | [2612.00055v3](https://certxiv.org/abs/certxiv:2612.00055v3) | 89 | TCB-0 |
| 002 | [2612.00057v2](https://certxiv.org/abs/certxiv:2612.00057v2) | 81 | TCB-0 |
| 004 | [2612.00056v2](https://certxiv.org/abs/certxiv:2612.00056v2) | 81 | TCB-0 |
| 007 | [2612.00058v5](https://certxiv.org/abs/certxiv:2612.00058v5) | 61 | TCB-0 |
| 008 | [2612.00060v4](https://certxiv.org/abs/certxiv:2612.00060v4) | 63 | TCB-2 |
| 010 | [2612.00066v1](https://certxiv.org/abs/certxiv:2612.00066v1) | 79 | TCB-2 |

No score was identified for 003, 005, 006 or 009. Numbers 011–014 refer to public addenda to 004, with no separate manuscripts in this snapshot.

## Decisions for existing work

| Experiment | Assessment | Next useful result or stopping point |
|---|---|---|
| [001](experiments/001/) Manhattan paths | Most complete manuscript | Separate the earlier three-dimensional work from the general construction and classification. Match every v3 theorem to its Lean declaration. Explore weighted coordinates only if the optima change. |
| [002](experiments/002/) Integral boxes | Strong follow-up | Seek three distinct minimisers at infinitely many squarefree volumes, then unbounded multiplicity. Count boxes up to permutation. Distinguish the formal construction from the analytic prime-counting input. |
| [003](experiments/003/) Net saturation | Archive as replication | Reopen for a new structural classification beyond the known lists at orders eight and ten. |
| [004](experiments/004/) Order 288 | Foundation for 011–014 | Credit the earlier counterexample. Keep the explicit families, formal example and catalogue-dependent minimality separate. |
| [005](experiments/005/) Five sages | Pause | Solver timeouts leave both possibilities open. Resume with a structural reduction, a verifiable protocol or an unsatisfiability certificate. |
| [006](experiments/006/) Cubic graphs | Narrow remaining question | Audit both directions of the 46-vertex SAT reduction before spending more search time. Existing larger counterexamples already settle the original conjecture. |
| [007](experiments/007/) Height bounds | One focused improvement | Check the sharp eventual location threshold below and record its upstream assumptions. |
| [008](experiments/008/) Rational distances | Highest potential with substantial proof risk | Start with the eight-anchor classification and sharp seven-anchor example. Have a geometer check the exceptional cases. Separate unconditional arithmetic from conditional uniformity. Check the complete Section 11 against the reviewed version, especially coefficient normalization and termination. |
| [009](experiments/009/) S-unit graphs | Targeted literature review | The finiteness criterion has prior art. Audit the four- and five-term reductions, including injectivity and degeneracies. Ask whether an unbounded hierarchy exists. |
| [010](experiments/010/) Exponent 42 | Continue structurally | Separate the catalogue-dependent minimum for squaring from the unrestricted pair question. Identify which new results in 012–013 go beyond the published reconstruction theorem. |

## Proposed papers and proof obligations

### 011 and 014 — one power versus two

[011 construction](experiments/004/abelian-sylow.md) · [014 reconstruction](experiments/004/hall-pair.md)

**Candidate strengthening of 011.** Keep the notation of the addendum. For prime $q\ge7$, prime power $Q$ with $q\mid Q-1$, replace the three markers by any $m$-subset $D$ of $\mathbb F_q$, where $3\le m<q$. Use the same diagonal action with $2q+m$ coordinates. The candidate lower bound on the number of distinct simultaneous power classes sharing all individual power graphs is

$$
\frac{\binom{q}{m}}{q(q-1)}.
$$

To establish it, check these steps for every allowed parameter.

1. The lines through the unselected centre have sizes $q,q,m$ and $q-2$ zeros. Other lines give $mq$ triples and $q(q-m)$ pairs. At a long-row point there are $m$ triples and $q-m$ pairs besides its row. A marker lies on its own row and $q$ triples. Recompute both weighted degree multisets, including supports of size at least two and degree zero.
2. Recover the columns from maximal nonempty neighbourhoods. The two size-$q$ rows identify the markers by complementation. When $m=3$, exclude the marker-only triple from the transversal matchings.
3. After a possible row swap, the induced permutations satisfy $g(i+d)=f(i)+h(d)$. Differences of two markers give a nonzero translation generating the prime field. Show that the induced marker map is affine. Necessity suffices for the lower bound because each affine orbit has size at most $q(q-1)$.
4. Compare with previous constructions giving many classes. Specify the growth variable. The proposed bound is exponential in $q$ at $m=\lfloor q/2\rfloor$, with group order $Q^{2q+m}q^3$.

**Audit of 014.** For coprime abelian kernel $A$ and abelian complement $B$, the proposed test uses the radicals of their orders. Verify the lift multiplicities for rooted trees, the subgroup counts separating complement primes, and the passage from matched fixed sets to an additive isomorphism via commuting projections. Check separately how normal Sylow subgroups recover matching factor orders when decompositions are initially unknown. The reconstructed bijection may differ from the input witness.

### 012 and 013 — which exponents suffice?

[012 colouring](experiments/004/mixed-primes.md) · [Prime tree argument](experiments/004/prime-powers.md) · [013 rotations](experiments/004/rotation-family.md) · [Reconstruction](experiments/004/rotation-reconstruction.md)

For 012, audit the induction on active components and the preservation of cross-block commutation. The proposed upper bound is the maximum of two and the chromatic number of the mixed-prime graph. An odd cycle alone gives no lower bound.

For 013, the pair (35, 36) works in the examples while (2, 3) separates them. Audit the incidence reconstruction and slope multiplicities. The open question requires agreement for **every** pair, allowing a different bijection per pair, with no single bijection for all powers. A counterexample must come from actual finite groups.

## 007 — candidate eventual threshold

Starting from the v5 level-one estimate, retain $3K_{f,1}<2^n$ and all upstream hypotheses. For $H<2^L$ and $n\ge L+2$, the branch $M^n\le4H$ forces $M<2$. In the other branch $M^{2n-9}\le27H^3$, a value $M\ge3$ would require

$$3^{2L-5}\le27\cdot2^{3L}.$$

This fails at $L=75$ and thereafter because the ratio grows by $9/8$ per step. The number 75 concerns this inequality alone. The upstream cutoff may dominate it.

Finish the proof by checking all primitive triples with $M=2$ and denominator one or two, including cancellation and both exponent parities. Compare with the existing half-value example at $n=L+1$. This concerns the location of all preimages. Uniqueness is a separate question.

## Reproduce the finite checks

Run the following with Python 3 and the standard library. Each row gives the prime, the number of affine orbits at half size rounded down, and the number of distinct line-size and point-incidence profiles on representatives. A dash skips the profile calculation. The last line checks the numerical inequality for 007. These computations do not enumerate groups or prove the general claims.

```python
from itertools import combinations

def representatives(q, m):
    remaining = set(combinations(range(q), m))
    while remaining:
        D = remaining.pop()
        remaining.difference_update(
            tuple(sorted((a*x+b) % q for x in D))
            for a in range(1, q) for b in range(q))
        yield D

def profile(q, D):
    P = ([(1,0,i) for i in range(q)] + [(0,1,i) for i in range(q)]
         + [(-1,1,d) for d in D])
    L = ([(1,a,b) for a in range(q) for b in range(q)]
         + [(0,1,b) for b in range(q)] + [(0,0,1)])
    hits = [[i for i,(x,y,z) in enumerate(P) if (a*x+b*y+c*z) % q == 0]
            for a,b,c in L]
    return (tuple(sorted(map(len, hits))),
            tuple(sorted(tuple(sorted(len(h) for h in hits if i in h))
                         for i in range(len(P)))))

for q in (7, 11, 13, 17, 19, 23):
    reps = list(representatives(q, q//2))
    print(q, len(reps), len({profile(q, D) for D in reps}) if q <= 13 else '-')
print(next(L for L in range(4, 100) if 3**(2*L-5) > 27*2**(3*L)))
```

```text
7 2 1
11 6 1
13 14 1
17 95 -
19 280 -
23 2694 -
75
```

## Before the next review or submission

- Check the current manuscript, commit and public version before carrying forward any score or replay claim. Record dated corrections and link the exact proof, counterexample or run that changed the assessment.
- Compare proposed theorems with prior art and the public addenda. Keep numerical evidence, hand proofs, formal statements and independent review distinct.
- certXiv lists these six works as journal articles. Disclose prior versions and AI assistance, check the target journal’s current rules and ask its editors about overlap before submitting related work. For example, the [Electronic Journal of Combinatorics checklist](https://www.combinatorics.org/ojs/index.php/eljc/about/submissions) addresses previous publication and authorship.
