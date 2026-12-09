# Exports, for the separating pairs of order at most 500, the power maps x -> x^t (t = 0..exp-1) as lists of
# positions in AsSSortedList(G).  Output: one line "G n i exp" followed by exp lines of n integers.
# usage: gap -q -A -b two_exponents_export.g > powers.txt
LoadPackage("smallgrp");;
SetPrintFormattingStatus("*stdout*", false);;
ExportPowers := function(n, i)
  local G, L, e, t, row, v;
  G := SmallGroup(n, i);
  L := AsSSortedList(G);
  e := Exponent(G);
  Print("G ", n, " ", i, " ", e, "\n");
  for t in [0..e-1] do
    row := List(L, x -> PositionSorted(L, x^t));
    for v in row do Print(v, " "); od;
    Print("\n");
  od;
end;;
for id in [ [288,610],[288,621],[432,95],[432,96],[486,165],[486,166],[486,103],[486,236],[486,105],[486,177],[486,238] ] do
  ExportPowers(id[1], id[2]);
od;
QUIT;
