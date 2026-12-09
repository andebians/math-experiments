Read("thmC.g");
# negative controls for TestPair: pairs of class-(i) groups with DIFFERENT order multisets must be rejected
L := [];
for N in [100, 147, 200, 294] do
  cand := [];
  for i in [1..NrSmallGroups(N)] do
    G := SmallGroup(N, i); D := ClassIDecomp(G);
    if D <> fail and D.b > 1 then Add(cand, [i, G, D, OU(G)]); fi;
  od;
  nrej := 0; nacc := 0; nsame := 0;
  for x in cand do for y in cand do
    if x[1] < y[1] and x[3].b = y[3].b and Size(x[3].A) = Size(y[3].A) then
      res := TestPair(x[2], x[3], y[2], y[3]);
      if x[4] = y[4] then nsame := nsame + 1; if res <> true then Print("UNEXPECTED rejection ", N, " ", x[1], " ", y[1], " ", res, "\n"); fi;
      else
        if res = true then nacc := nacc + 1; Print("UNEXPECTED acceptance ", N, " ", x[1], " ", y[1], "\n");
        else nrej := nrej + 1; fi;
      fi;
    fi;
  od; od;
  Print("order ", N, ": ", Length(cand), " non-abelian-type candidates; pairs with different order multisets rejected: ",
        nrej, ", wrongly accepted: ", nacc, "; pairs with equal multisets (accepted): ", nsame, "\n");
od;
QUIT;
