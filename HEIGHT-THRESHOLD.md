# 007 · First height outside the small box

16 December 2026 · AI-assisted hand proof, pending independent review and Lean formalization. This develops the threshold suggestion from the v5 review. Source is [007, v5](https://certxiv.org/abs/certxiv:2612.00058v5), theorem “two branches”, TeX labels thm:two and eq:two, and the remark following the bounded-height theorem. The argument below uses only the stated numerical alternatives.

## Proposition

Write $x=a/q,\ y=b/q$ in primitive common coordinates with $q>0$ and $\gcd(a,b,q)=1$. Let $M=\max(|a|,|b|,q)$ and let $H$ be the maximum of the absolute numerator and positive denominator of $x^n+3y^n$ in lowest terms. Assume $n\ge77$ and that every such triple satisfies

$$M^n\le4H\qquad\text{or}\qquad M^{2n-9}\le27H^3.$$

In v5 these alternatives follow at level one with the maximum-form input AbcMax 1 K and $3K<2^n$. The numerical condition $n\ge77$ does not discharge this separate cutoff.

Then the minimum height over rational inputs outside $\{-1,0,1\}^2$ is exactly $2^{n-2}$. The minimisers are precisely $(a/2,b/2)$ with $a,b\in\{-1,1\}$ and $a^n=b^n$. Thus there are two for odd $n$ and four for even $n$.

## Proof

Suppose $H\le2^{n-2}$. In the first branch $M^n\le2^n$. In the second, $M\ge3$ would imply

$$3^{2n-9}\le27\cdot2^{3n-6}.$$

At $n=77$ the reverse strict inequality holds by integer comparison, and the ratio grows by $9/8$ at each step. Thus $M\le2$ in either branch. Outside the box we must have $M=2$.

* If $q=1$ and $|b|=2$, the absolute output is at least $2\cdot2^n$ by the reverse triangle inequality. Otherwise $|a|=2$ and it is at least $2^n-3$. Both exceed the proposed minimum.
* If $q=2$, primitivity forces an odd numerator among $a,b$. Exactly one odd makes the unreduced output numerator odd, leaving denominator $2^n$. If both are odd they are signs. Equal powers give absolute numerator four before reduction, and unequal powers give two. The resulting heights are $2^{n-2}$ and $2^{n-1}$ respectively.

The pair $(1/2,1/2)$ attains the first value. This proves the minimum and the complete equality list.

## Threshold consequence

For each fixed eligible exponent and integer $L\ge0$, all preimages of outputs of height strictly below $2^L$ lie in the box exactly when $n\ge L+2$. For the eventual least-exponent assertion, fix a uniform level-one $K$ and take $L\ge75$ with $3K<2^{L+2}$. Every $n\ge L+2$ then qualifies. Every $2\le n\le L+1$ fails by the same half-value example without any upstream estimate. The integer threshold concerns location, with no restriction to odd exponents.

## Finite regression check

Python 3.9+ with the standard library. The check covers 32 primitive boundary triples for each of 74 exponents. It checks the integer crossover and the equality cases. The universal large-$M$ exclusion uses the two-branch hypothesis above.

```python
from fractions import Fraction
from math import gcd
from itertools import product

for n in range(77, 151):
    values = {}
    for a, b, q in product(range(-2,3), range(-2,3), (1,2)):
        if max(abs(a),abs(b),q) != 2 or gcd(a,b,q) != 1:
            continue
        z = Fraction(a**n+3*b**n, q**n)
        values[a,b,q] = max(abs(z.numerator), z.denominator)
    winners = {t for t,h in values.items() if h == 2**(n-2)}
    expected = {(a,b,2) for a,b in product((-1,1),repeat=2) if a**n == b**n}
    if min(values.values()) != 2**(n-2) or winners != expected:
        raise ValueError(n)
print(len(values), "triples per exponent, 77 through 150")
print(next(n for n in range(5,100) if 3**(2*n-9) > 27*2**(3*n-6)))
```
