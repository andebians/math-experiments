"""GL(k,2)-orbits on multiplicity functions m : F_2^k -> Z_{>=0} (tuples indexed by the 2^k vectors), computed by
union-find over the transvections v -> v + v_i e_j (i != j), which generate GL(k,2) = SL(k,2)."""


def transvections(k):
    gens = []
    for i in range(k):
        for j in range(k):
            if i != j:
                gens.append(tuple(v ^ (1 << j) if (v >> i) & 1 else v for v in range(2 ** k)))
    return gens


def orbit_labels(vecs, k):
    vecs = [tuple(v) for v in vecs]
    pos = {v: i for i, v in enumerate(vecs)}
    parent = list(range(len(vecs)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for g in transvections(k):
        for i, v in enumerate(vecs):
            w = tuple(v[g[c]] for c in range(2 ** k))
            j = pos[w]          # the set of all functions with a given sum is GL-invariant
            a, b = find(i), find(j)
            if a != b:
                parent[a] = b
    return {v: find(i) for i, v in enumerate(vecs)}
