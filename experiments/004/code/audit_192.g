# For each pair, find t with Gamma_t non-isomorphic, certified by an explicit iso-invariant computed in GAP:
# multiset over vertices x of [indeg(x), periodic?, cycle length, sorted indegrees of preimages].
Read("audit_192_pairs.g");
Prof := function(G, t)
  local els, img, pre, per, x, i, j, k, y, cyc, res;
  els := AsSSortedList(G); img := List(els, x -> Position(els, x^t));
  pre := List(els, x -> []); for i in [1..Length(els)] do Add(pre[img[i]], i); od;
  res := [];
  for i in [1..Length(els)] do
    # periodic iff i returns to itself under iteration
    j := img[i]; k := 1; while j <> i and k <= Length(els) do j := img[j]; k := k + 1; od;
    Add(res, [Length(pre[i]), j = i, SortedList(List(pre[i], y -> Length(pre[y]))), k]);
  od;
  return Collected(res);
end;
sep := 0; unsep := [];
for p in Pairs192 do
  G := SmallGroup(192, p[1]); H := SmallGroup(192, p[2]); found := false;
  for t in [0..Exponent(G)-1] do
    if Prof(G, t) <> Prof(H, t) then found := t; break; fi;
  od;
  if found <> false then sep := sep + 1; else Add(unsep, p); fi;
od;
Print("order-192 pairs with different Lambda: ", Length(Pairs192), "; separated by GAP profile invariant: ", sep, "; unseparated: ", unsep, "\n");
QUIT;
