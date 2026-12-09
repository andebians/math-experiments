"""Direct check of the combinatorial lemmas behind the constructions (RESULT.md, Lemma 6.1 and the
Gray order of the orthants), independently of any box.

  (i)  reps_all_odd(q): one vector of each antipodal pair of non-zero sign vectors, consecutive ones
       weakly agree, the last one is a signed unit vector.
  (ii) ham_W(q), q >= 2: every non-zero sign vector exactly once, consecutive ones weakly agree.
  (iii) gray_binary(n): all of {-1,1}^n, consecutive ones differ in exactly one coordinate.
"""
import sys
from construct import reps_all_odd, ham_W, gray_binary, neg


def weakly_agree(a, b):
    return all(x * y != -1 for x, y in zip(a, b))


def main(maxq, maxn):
    for q in range(1, maxq + 1):
        R = reps_all_odd(q)
        zero = (0,) * q
        assert len(R) == (3 ** q - 1) // 2
        assert zero not in R
        full = set(R) | {neg(t) for t in R}
        assert len(set(R)) == len(R) and len(full) == 3 ** q - 1, "not one per antipodal pair"
        assert all(weakly_agree(a, b) for a, b in zip(R, R[1:]))
        assert sum(abs(x) for x in R[-1]) == 1, "last vector is not a unit vector"
        if q >= 2:
            H = ham_W(q)
            assert len(H) == 3 ** q - 1 == len(set(H)) and zero not in H
            assert all(weakly_agree(a, b) for a, b in zip(H, H[1:]))
        print(f"q={q}: Lemma 6.1 (i){' and (ii)' if q >= 2 else ''} OK  ({(3**q-1)//2} pairs)")
    for n in range(0, maxn + 1):
        G = gray_binary(n)
        assert len(G) == 2 ** n == len(set(G))
        assert all(sum(x != y for x, y in zip(a, b)) == 1 for a, b in zip(G, G[1:]))
    print(f"binary Gray order OK for n <= {maxn}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10, int(sys.argv[2]) if len(sys.argv) > 2 else 16)
