# Referee A -- export, for groups of the SmallGroups library, the cyclic power lists of all elements:
# line "G n i c e N" (order, id, class index, exponent, number of elements), then one line per element x of
# AsSSortedList(G): the 0-based positions of x^0, x^1, ..., x^(ord(x)-1).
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
ExportGroup := function(out, n, i, c)
  local G, els, x, y, k, line, o;
  G := SmallGroup(n, i);
  els := AsSSortedList(G);
  AppendTo(out, "G ", n, " ", i, " ", c, " ", Exponent(G), " ", Length(els), "\n");
  for x in els do
    o := Order(x); y := One(G); line := [];
    for k in [1..o] do Add(line, PositionSorted(els, y) - 1); y := y*x; od;
    AppendTo(out, JoinStringsWithSeparator(List(line, String), " "), "\n");
  od;
end;
# part 1: all order-multiset classes with >= 2 non-nilpotent groups, non-prime-power orders < 288
out := OutputTextFile("pw_min.txt", false);
SetPrintFormattingStatus(out, false);
cidx := 0; ng := 0;
for n in [2..287] do
  if IsPrimePowerInt(n) then continue; fi;
  keys := []; mem := [];
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if not IsNilpotentGroup(G) then
      o := OU(G); pos := Position(keys, o);
      if pos = fail then Add(keys, o); Add(mem, [i]); else Add(mem[pos], i); fi;
    fi;
  od;
  for cl in mem do
    if Length(cl) >= 2 then
      cidx := cidx + 1;
      for i in cl do ExportGroup(out, n, i, cidx); ng := ng + 1; od;
    fi;
  od;
od;
CloseStream(out);
Print("exported ", ng, " groups in ", cidx, " classes\n");
# part 2: the groups named in Section 8 of the note
out := OutputTextFile("pw_sec8.txt", false);
SetPrintFormattingStatus(out, false);
for p in [[288,610],[288,621],[432,95],[432,96],[486,165],[486,166],[486,103],[486,236],[486,105],[486,177],[486,238]] do
  ExportGroup(out, p[1], p[2], 0);
od;
CloseStream(out);
QUIT;
