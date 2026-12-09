# Referee A -- extra checks made against the version of the note of 01:05 (own script).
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
# (1) the two groups of order 273 named after Theorem 4
for id in [3, 4] do
  G := SmallGroup(273, id);
  S3 := SylowSubgroup(G, 3); S7 := SylowSubgroup(G, 7); S13 := SylowSubgroup(G, 13);
  Print("SmallGroup(273,", id, "): ", StructureDescription(G), "; |C_S3(S7)| = ", Size(Centralizer(S3, S7)),
        ", |C_S3(S13)| = ", Size(Centralizer(S3, S13)), "; order multiset ", OU(G), "\n");
od;
Print("isomorphic: ", IdGroup(SmallGroup(273,3)) = IdGroup(SmallGroup(273,4)), "\n");
# (2) the order-multiset class of SmallGroup(288,610) (positive control quoted after Theorem 5)
o0 := OU(SmallGroup(288, 610));
cls := Filtered([1..NrSmallGroups(288)], i -> OU(SmallGroup(288, i)) = o0);
Print("order-multiset class of SmallGroup(288,610) among the ", NrSmallGroups(288), " groups of order 288: ", cls, "\n");
out := OutputTextFile("pw_288.txt", false);
SetPrintFormattingStatus(out, false);
for i in cls do ExportGroup(out, 288, i, 0); od;
CloseStream(out);
# (3) groups with all Sylow subgroups cyclic, orders <= 400 (the range of the note's Remark "checks")
nz := 0; ncl := 0; multi := [];
for n in [1..400] do
  if n = 1 or IsPrimePowerInt(n) then nz := nz + 1; ncl := ncl + 1; continue; fi;   # only the cyclic group
  if NrSmallGroups(n) > 5000 then Print("order ", n, " not enumerated (", NrSmallGroups(n), " groups)\n"); continue; fi;
  keys := []; mem := [];
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if ForAll(PrimeDivisors(n), p -> IsCyclic(SylowSubgroup(G, p))) then
      nz := nz + 1; o := OU(G); pos := Position(keys, o);
      if pos = fail then Add(keys, o); Add(mem, [i]); else Add(mem[pos], i); fi;
    fi;
  od;
  ncl := ncl + Length(mem);
  for c in mem do if Length(c) >= 2 then Add(multi, [n, c]); fi; od;
od;
Print("groups with cyclic Sylow subgroups of order <= 400 (384 excluded): ", nz, "; order-multiset classes: ", ncl,
      "; classes with >= 2 groups: ", multi, "\n");
QUIT;
