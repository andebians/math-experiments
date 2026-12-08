# For each order n in [N1..N2] (non-prime-powers), group non-nilpotent SmallGroups by order multiset (~6);
# export power sequences for classes of size >= 2.  Output: cand_<N1>_<N2>.txt
# Line format: n id | for each element k (1-based in AsSSortedList): indices of x^0..x^(ord-1) separated by ','
SearchRange := function(N1, N2, fname)
  local n, i, G, om, classes, key, cls, els, out, x, k, pos, line, ncand;
  out := OutputTextFile(fname, false); SetPrintFormattingStatus(out, false); ncand := 0;
  for n in [N1..N2] do
    if n = 1 or IsPrimePowerInt(n) then continue; fi;
    classes := rec();
    for i in [1..NrSmallGroups(n)] do
      G := SmallGroup(n, i);
      if IsNilpotentGroup(G) then continue; fi;
      om := String(Collected(List(AsList(G), Order)));
      if not IsBound(classes.(om)) then classes.(om) := []; fi;
      Add(classes.(om), i);
    od;
    for key in RecNames(classes) do
      cls := classes.(key);
      if Length(cls) < 2 then continue; fi;
      for i in cls do
        G := SmallGroup(n, i); els := AsSSortedList(G); ncand := ncand + 1;
        AppendTo(out, "G ", n, " ", i, "\n");
        for x in els do
          line := JoinStringsWithSeparator(List([0..Order(x)-1], k -> String(PositionSorted(els, x^k))), ",");
          AppendTo(out, line, "\n");
        od;
      od;
    od;
    Print("order ", n, " done, cumulative candidates ", ncand, "\n");
  od;
  CloseStream(out);
end;
