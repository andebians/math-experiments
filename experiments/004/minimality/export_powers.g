# export_powers.g -- GENERATOR SIDE ONLY (not used by the verifier).
#
# For every non-prime-power order n in [N1..N2], group the non-nilpotent groups
# SmallGroup(n,i) by their multiset of element orders, and for every class with
# at least two groups write the power sequences of all elements to
#   work/pow_<n>.txt
# Line format:
#   G <n> <i>
#   then one line per element k = 1..n of AsSSortedList(SmallGroup(n,i)):
#   the positions (in AsSSortedList) of x^0, x^1, ..., x^(ord(x)-1), comma separated.
#
# ExportClassOf(n, i0) does the same for the single order-multiset class that
# contains SmallGroup(n, i0) and writes work/pow_<n>_class<i0>.txt (positive control).
#
# Usage (from this directory):
#   echo 'Read("export_powers.g"); ExportRange(2,287); QUIT;' | gap -q -A -b
#   echo 'Read("export_powers.g"); ExportClassOf(288,610); QUIT;' | gap -q -A -b

WriteGroupPowers := function(out, n, i)
  local G, els, x, k;
  G := SmallGroup(n, i); els := AsSSortedList(G);
  AppendTo(out, "G ", n, " ", i, "\n");
  for x in els do
    AppendTo(out, JoinStringsWithSeparator(
      List([0 .. Order(x) - 1], k -> String(PositionSorted(els, x^k))), ","), "\n");
  od;
end;

OrderClasses := function(n)
  # returns the list of classes (lists of ids) of non-nilpotent groups of order n
  # with a common multiset of element orders, in order of first occurrence
  local keys, classes, i, G, om, p;
  keys := []; classes := [];
  for i in [1 .. NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if IsNilpotentGroup(G) then continue; fi;
    om := Collected(List(AsList(G), Order));
    p := Position(keys, om);
    if p = fail then Add(keys, om); Add(classes, [i]);
    else Add(classes[p], i); fi;
  od;
  return classes;
end;

ExportRange := function(N1, N2)
  local n, cls, c, i, out, fname, ng;
  for n in [N1 .. N2] do
    if n = 1 or IsPrimePowerInt(n) then continue; fi;
    cls := Filtered(OrderClasses(n), c -> Length(c) >= 2);
    if Length(cls) = 0 then continue; fi;
    fname := Concatenation("work/pow_", String(n), ".txt");
    out := OutputTextFile(fname, false); SetPrintFormattingStatus(out, false);
    ng := 0;
    for c in cls do for i in c do WriteGroupPowers(out, n, i); ng := ng + 1; od; od;
    CloseStream(out);
    Print("order ", n, ": ", Length(cls), " classes, ", ng, " groups exported\n");
  od;
end;

ExportClassOf := function(n, i0)
  local cls, c, i, out, fname;
  cls := Filtered(OrderClasses(n), c -> i0 in c);
  fname := Concatenation("work/pow_", String(n), "_class", String(i0), ".txt");
  out := OutputTextFile(fname, false); SetPrintFormattingStatus(out, false);
  for c in cls do for i in c do WriteGroupPowers(out, n, i); od; od;
  CloseStream(out);
  Print("order ", n, ": class of id ", i0, " has ", Length(cls[1]), " groups: ", cls[1], "\n");
end;
