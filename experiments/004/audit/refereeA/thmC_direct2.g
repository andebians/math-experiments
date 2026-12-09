Read("thmC.g");
# same RunDirect as in thmC_direct.g
RunDirect := function(invs, b)
  local A, Aut, reps, phi, B, g, hom, G, D, o, keys, classes, pos, cls, base, j, res, nfail, npairs, t0;
  t0 := Runtime();
  A := AbelianGroup(IsPcGroup, invs);
  Aut := AutomorphismGroup(A);
  reps := Filtered(List(ConjugacyClasses(Aut), Representative), x -> b mod Order(x) = 0);
  B := CyclicGroup(IsPcGroup, b);
  g := First(Elements(B), x -> Order(x) = b);
  keys := []; classes := [];
  for phi in reps do
    hom := GroupHomomorphismByImages(B, Aut, [g], [phi]);
    G := SemidirectProduct(B, hom, A);
    D := ClassIDecomp(G);
    if D = fail then Print("  ?? not recognised as class (i)\n"); continue; fi;
    o := OU(G);
    pos := Position(keys, o);
    if pos = fail then Add(keys, o); Add(classes, [[Order(phi), G, D]]);
    else Add(classes[pos], [Order(phi), G, D]); fi;
  od;
  nfail := 0; npairs := 0;
  for cls in classes do
    base := cls[1];
    for j in [2..Length(cls)] do
      npairs := npairs + 1;
      res := TestPair(cls[j][2], cls[j][3], base[2], base[3]);
      if res <> true then
        nfail := nfail + 1;
        Print("FAILURE A = ", invs, ", b = ", b, ": ", res, "\n");
      fi;
    od;
  od;
  Print("A = ", invs, ", b = ", b, " (order ", Size(A)*b, "): ", Length(reps), " actions, ", Length(classes),
        " order-multiset classes (sizes ", SortedList(List(classes, Length)), "), bijections verified: ",
        npairs - nfail, " of ", npairs, "; failures: ", nfail, "; ", Runtime() - t0, " ms\n");
end;
for job in [ [[3,3,9],2], [[3,3,9],4], [[3,3,9],8], [[3,9,9],8], [[3,3,5,5],8], [[3,3,5,5],24], [[3,3,7,7],6],
             [[2,2,3,3],5], [[2,2,2,3,3],7], [[2,2,2,2,3,3],5], [[4,4,3,3],1], [[7,7,7],6], [[5,5,5],12] ] do
  RunDirect(job[1], job[2]);
od;
QUIT;
