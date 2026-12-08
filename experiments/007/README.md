# Conditional Effective Decoding of Rational Polynomial Injections

8 December 2026. Conditional research note. Novelty not established; Lean draft unchecked.

## Upstream hypotheses

Source: [announcement](https://x.com/alpoge/status/2130080183470411888), [archive](https://alpo.ge/statements_only.tar.gz), [mirror pinned at cf33598912f22fb27710f3dc09dba2623aa1c0af](https://github.com/riccardobrasca/statements_12_07/tree/cf33598912f22fb27710f3dc09dba2623aa1c0af). Direct archive retrieval failed (DNS); mirror identity is not independently verified. Its declarations contain `sorry`. No upstream theorem is treated as established.

Let T_0(t)=t and T_{j+1}(t)=2^{T_j(t)}.

A: `AbcInequalityRationals.Statement` says that for each j≥0 and positive coprime natural a,b with a+b=c, c≤T_3(12j+90) rad(abc)^(1+1/(j+1)). Use only j=0, K=T_3(90), so c≤K rad(abc)^2. Blob d8cda33add567d0deb86d966a8572eb39fe2c4db.

I: `FueterPolyaExplicit.Statement` says that for each odd natural n≥T_6(421), the map (x,y)↦x^n+3y^n is injective on rational pairs. Blob 96b2a1b36c424131716ec4b043b78e5b6735cccc.

## Proposition (conditional on A)

Write z=u/v in lowest terms, v>0, H=max(|u|,v), and x=a/q,y=b/q with q>0 and gcd(a,b,q)=1. If n≥7 and x^n+3y^n=z, then M^(n−6)≤27KH^6, where M=max(|a|,|b|,q).

Proof: for nonzero u,a,b, put A'=v a^n, B'=3v b^n, C'=u q^n and g=gcd(|A'|,|B'|,|C'|). For every prime at least one of a,b,q is a unit, so the valuation of g is at most the valuation of 3|u|v. Thus g divides 3|u|v. Divide by g and rearrange signs to a positive coprime abc triple. Its largest term is at least M^n/g and its radical is at most rad(3uvabq)≤3|u|v M^3. Hence M^n≤gK(3|u|v M^3)^2≤27KH^6 M^6. Cancel. If u=0, nonzero a,b are impossible by 3-adic valuation (n would divide 1); thus a=b=0 and q=1. If one of a,b vanishes, the surviving numerator and denominator are coprime before multiplication by 3, so H≥M^n/3. QED.

## Consequences

- Finite exact membership search by enumerating primitive triples with M≤floor((27KH^6)^(1/(n−6))). Unique decoding under I for its odd exponents.
- Set D=5+T_2(90), L=bitlength(H), N0=T_6(421). Since 27K<2^D and H<2^L, M^(n−6)<2^(D+6L). If n≥6+D+6L, then M<2, so odd-exponent images on the height ball stabilize to E={−4,…,4} intersected with the ball. Even exponents give {0,1,3,4}.
- Unknown exponent: for z outside E, enumerate odd n in [N0,6+D+6L) and test membership. For z in E the balanced ternary pair works for all odd n, and I rules out all other pairs for n≥N0. This gives a finite or constant-tail description of all exponent-labelled preimages, not merely membership in a single image.
- Promise regime: if (n−6) floor(log2(L+1))≥D+6L, M<2^floor(log2(L+1))≤L+1. Enumerate O((L+1)^3) primitive triples. If n≥6+D+6L use the digit alphabet directly; otherwise n=O(L) with D fixed, so power calculations use O(n log(L+1)+L) bits and polynomial time. Under A, recognition and finding a preimage are polynomial-time on this promise; under I, the preimage is unique for its range. No general polynomial-time inversion, practical algorithm, or cryptographic implication is asserted. Threshold constants are fixed computable integers, but astronomical.

## Unconditional restricted case

If reduced denominators of x,y are coprime and their nth powers have the same sign, H≥M^n/3 for n≥2. At each p|q exactly one of a,b is a unit. Cancellation with q^n is impossible except for at most one factor 3 (when p=3 and b is the unit); same-sign terms ensure |a^n+3b^n|≥max(|a|^n,|b|^n). The zero pair is immediate. This yields the analogous finite search within the restricted domain, without either announcement.

## Novelty assessment

Cornelissen's [1999 work](https://doi.org/10.1016/S0764-4442(99)80002-0) already treats conditional injectivity of this polynomial using generalized abc; [2026 TCS work](https://doi.org/10.1016/j.tcs.2026.116158) discusses that prior art. See also [Poonen](https://arxiv.org/abs/0902.3961) for Bombieri–Lang conditional injections and [Alpöge–Lawrence](https://arxiv.org/abs/2408.11653) on conditional algorithmic Mordell. The abc method for generalized Fermat-type height bounds is classical. Searches for rational polynomial injection + decidable image/decoding/height, Cornelissen + decidability, and AI mathematics repository searches did not identify the exact uniform inverse-height and high-exponent complexity formulation. This is not proof of novelty; the 1999 paper was not read in full. The result should be treated as a candidate synthesis, not a newly established breakthrough.

## Reproduction and limitations

Run `python3 code/check.py` (standard library only). This checks the normalization inequalities on 2,685 finite test cases and seven digit alphabets, not the abc theorem. To try the Lean draft, clone the pinned mirror, check out the stated commit, install its prescribed Lean toolchain, run `lake exe cache get` and `lake build`, copy `code/Domino.lean` to the mirror root and run `lake env lean Domino.lean`. Inspect `#print axioms` output. No checker was available in this environment; the Lean file is a partial draft, not a verified proof. It covers the normalized bound and uniqueness, not the valuation argument or algorithms. No upstream `statement` theorem is invoked. Full dependency audit remains outstanding. See audit.md for the preliminary 41-file capability inventory and opportunity ranking. The original archive could not be downloaded and complex definitions were not fully unfolded. GitHub refused both write endpoints with HTTP 403; publication remains pending. No force-push attempted.