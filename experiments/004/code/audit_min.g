# Independent GAP-only audit for orders 2..287 (non-prime-power).
# For non-nilpotent groups with equal order multiset, separate pairs by the ~5-invariant
#   S(G) = [ Collected(in-degrees of Gamma_t) : t in [0..exp-1] ]  (in-degree of y = #{x : x^t = y}).
# Report pairs NOT separated (these must then be handled via Lambda + Thm 1.7).
res := [];
for n in [2..287] do
  if IsPrimePowerInt(n) then continue; fi;
  cl := rec();
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if IsNilpotentGroup(G) then continue; fi;
    k := String(Collected(List(AsList(G), Order)));
    if not IsBound(cl.(k)) then cl.(k) := []; fi; Add(cl.(k), i);
  od;
  for k in RecNames(cl) do
    if Length(cl.(k)) < 2 then continue; fi;
    sig := List(cl.(k), function(i) local G, els, e;
      G := SmallGroup(n, i); els := AsList(G); e := Exponent(G);
      return List([0..e-1], t -> Collected(List(Collected(List(els, x -> x^t)), c -> c[2])));
    end);
    for a in [1..Length(sig)] do for b in [a+1..Length(sig)] do
      if sig[a] = sig[b] then Add(res, [n, cl.(k)[a], cl.(k)[b]]); fi;
    od; od;
  od;
od;
Print("pairs of order < 288 not separated by in-degree invariant: ", Length(res), "\n", res, "\n");
QUIT;
