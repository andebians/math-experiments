# Referee A -- Theorem C(i): exhaustive test on the SmallGroups library (own script).
# For every order N in the given list: all groups G = A x| B with A abelian, B cyclic,
# gcd(|A|,|B|) = 1 are found (normalised form: A = product of all normal Sylow subgroups),
# grouped by order multiset, and for every group in a class a bijection onto the first
# group of the class is built as in the proof and then CHECKED by brute force:
# bijectivity and f(x^t) = f(x)^t for all x and all t modulo the exponent.

OU := function(G)
  local res, c, cl;
  res := List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]);
  Sort(res);
  cl := [];
  for c in res do
    if Length(cl) > 0 and cl[Length(cl)][1] = c[1] then
      cl[Length(cl)][2] := cl[Length(cl)][2] + c[2];
    else Add(cl, ShallowCopy(c)); fi;
  od;
  return cl;
end;

ClassIDecomp := function(G)
  local ps, A, p, S, B, h, bps;
  if not IsSolvableGroup(G) then return fail; fi;
  ps := PrimeDivisors(Size(G));
  A := TrivialSubgroup(G); bps := [];
  for p in ps do
    S := SylowSubgroup(G, p);
    if IsNormal(G, S) then A := ClosureGroup(A, S); else Add(bps, p); fi;
  od;
  if not IsAbelian(A) then return fail; fi;
  if Length(bps) = 0 then return rec(A := A, B := TrivialSubgroup(G), h := One(G), b := 1); fi;
  B := HallSubgroup(G, bps);
  if not IsCyclic(B) then return fail; fi;
  h := First(Elements(B), x -> Order(x) = Size(B));
  return rec(A := A, B := B, h := h, b := Size(B));
end;

# e_d on the abelian normal subgroup A: x -> (prod_{j<d} x^(g^j))^(1/d), g = h^(b/d)
Ed := function(D, d, x)
  local g, y, z, j, e;
  if d = 1 then return x; fi;
  g := D.h^(D.b/d); y := One(D.A); z := x;
  for j in [1..d] do y := y*z; z := z^g; od;
  e := Exponent(D.A);
  if e = 1 then return y; fi;
  return y^((1/d) mod e);
end;

# epsilon_n for n | b
Eps := function(D, n, x)
  local f, l, k, j, y;
  y := x;
  for f in Collected(FactorsInt(D.b)) do
    l := f[1]; k := f[2]; j := 0;
    while n mod l^(j+1) = 0 do j := j+1; od;
    if j = 0 then y := Ed(D, l^k, y);
    else y := Ed(D, l^(k-j), y) * Ed(D, l^(k-j+1), y)^-1; fi;
  od;
  return y;
end;

AbIso := function(M, M2)
  local g1, g2, o1, o2;
  if AbelianInvariants(M) <> AbelianInvariants(M2) then return fail; fi;
  if Size(M) = 1 then return GroupHomomorphismByImages(M, M2, [One(M)], [One(M2)]); fi;
  g1 := ShallowCopy(IndependentGeneratorsOfAbelianGroup(M));
  g2 := ShallowCopy(IndependentGeneratorsOfAbelianGroup(M2));
  o1 := List(g1, Order); o2 := List(g2, Order);
  SortParallel(o1, g1); SortParallel(o2, g2);
  if o1 <> o2 then return fail; fi;
  return GroupHomomorphismByImages(M, M2, g1, g2);
end;

# returns true if a power-preserving bijection G -> H was built and verified, else a string
TestPair := function(G, DG, H, DH)
  local b, divs, n, MG, MH, isos, gens, alpha, hom, d, els, img, i, g, g2, C, T, u, au, c, x, y,
        pos, e, t, xt, yt, total;
  if Size(DG.A) <> Size(DH.A) then return "normalisation: |A| differs"; fi;
  b := DG.b; divs := DivisorsInt(b);
  for d in divs do
    if AbelianInvariants(Centralizer(DG.A, DG.h^(b/d))) <> AbelianInvariants(Centralizer(DH.A, DH.h^(b/d))) then
      return Concatenation("A_d not isomorphic for d = ", String(d));
    fi;
  od;
  gens := GeneratorsOfGroup(DG.A);
  MG := []; MH := []; isos := [];
  total := 1;
  for n in divs do
    MG[n] := Subgroup(DG.A, List(gens, x -> Eps(DG, n, x)));
    MH[n] := Subgroup(DH.A, List(GeneratorsOfGroup(DH.A), x -> Eps(DH, n, x)));
    total := total * Size(MG[n]);
    isos[n] := AbIso(MG[n], MH[n]);
    if isos[n] = fail then return Concatenation("M_n not isomorphic for n = ", String(n)); fi;
  od;
  if total <> Size(DG.A) then return "A is not the direct sum of the M_n"; fi;
  alpha := function(x)
    local r, n;
    r := One(DH.A);
    for n in divs do r := r * Image(isos[n], Eps(DG, n, x)); od;
    return r;
  end;
  if Length(gens) = 0 then
    hom := GroupHomomorphismByImages(DG.A, DH.A, [One(DG.A)], [One(DH.A)]);
  else
    hom := GroupHomomorphismByImages(DG.A, DH.A, gens, List(gens, alpha));
  fi;
  if hom = fail or not IsBijective(hom) then return "alpha is not an isomorphism"; fi;
  for d in divs do
    if Image(hom, Centralizer(DG.A, DG.h^(b/d))) <> Centralizer(DH.A, DH.h^(b/d)) then
      return Concatenation("alpha(A_d) <> A'_d for d = ", String(d));
    fi;
  od;
  els := AsSSortedList(G); img := [];
  for i in [0..b-1] do
    g := DG.h^i; g2 := DH.h^i;
    C := Centralizer(DG.A, g);
    T := RightTransversal(DG.A, C);
    for u in T do
      au := Image(hom, u);
      for c in C do
        x := u*g*u^-1*c;
        y := au*g2*au^-1*Image(hom, c);
        pos := PositionSorted(els, x);
        if IsBound(img[pos]) then return "F not well defined / not injective on the domain"; fi;
        img[pos] := y;
      od;
    od;
  od;
  if Length(img) <> Size(G) or not IsDenseList(img) then return "F not defined everywhere"; fi;
  if Size(Set(img)) <> Size(H) then return "F not injective"; fi;
  e := Exponent(G);
  if Exponent(H) <> e then return "exponents differ"; fi;
  for i in [1..Length(els)] do
    x := els[i]; y := img[i];
    xt := One(G); yt := One(H);
    for t in [0..e-1] do
      # here xt = x^t, yt = y^t
      if img[PositionSorted(els, xt)] <> yt then
        return Concatenation("F(x^t) <> F(x)^t for t = ", String(t));
      fi;
      xt := xt*x; yt := yt*y;
    od;
  od;
  return true;
end;

RunOrders := function(orders, limit)
  local N, i, G, D, L, o, classes, keys, k, pos, cls, base, j, res, nclass, npairs, nfail, ngroups,
        nnoncyc, skipped, t0, sum;
  nclass := 0; npairs := 0; nfail := 0; ngroups := 0; nnoncyc := 0; skipped := [];
  t0 := Runtime();
  for N in orders do
    if IsPrimePowerInt(N) or N = 1 then continue; fi;
    if NrSmallGroups(N) > limit then Add(skipped, N); continue; fi;
    L := []; keys := []; classes := [];
    for i in [1..NrSmallGroups(N)] do
      G := SmallGroup(N, i);
      D := ClassIDecomp(G);
      if D <> fail then
        ngroups := ngroups + 1;
        o := OU(G);
        pos := Position(keys, o);
        if pos = fail then Add(keys, o); Add(classes, [[i, G, D]]);
        else Add(classes[pos], [i, G, D]); fi;
      fi;
    od;
    for cls in classes do
      if Length(cls) >= 2 then
        nclass := nclass + 1;
        base := cls[1];
        for j in [2..Length(cls)] do
          npairs := npairs + 1;
          if not IsCyclic(base[3].A) then nnoncyc := nnoncyc + 1; fi;
          res := TestPair(cls[j][2], cls[j][3], base[2], base[3]);
          if res <> true then
            nfail := nfail + 1;
            Print("FAILURE order ", N, ": (", N, ",", cls[j][1], ") -> (", N, ",", base[1], "): ", res, "\n");
          fi;
        od;
        Print("  order ", N, ": class ", List(cls, c -> c[1]), "  A = ", AbelianInvariants(base[3].A),
              ", b = ", base[3].b, "\n");
      fi;
    od;
  od;
  Print("SUMMARY orders ", orders[1], "..", orders[Length(orders)], ": groups in class (i): ", ngroups,
        "; classes with >= 2 groups: ", nclass, "; bijections built and verified: ", npairs - nfail,
        " of ", npairs, " (", nnoncyc, " with A non-cyclic); failures: ", nfail,
        "; skipped orders (too many groups): ", skipped, "; time ", Runtime() - t0, " ms\n");
end;
