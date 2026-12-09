# Referee A -- Theorem C(i): direct constructions A x| C_b for chosen abelian A (mostly non-cyclic),
# all actions (one per conjugacy class of elements of Aut(A) of order dividing b, including the
# trivial and all non-faithful ones).  Covers orders skipped in the SmallGroups run and orders > 2000.
Read("thmC.g");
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
for job in [ [[3,9],2], [[3,9],4], [[3,9],8], [[9,9],2], [[9,9],4], [[9,9],8], [[9,9],16],
             [[3,3],8], [[3,3],16], [[5,5],24], [[5,5],48], [[7,7],6], [[7,7],48],
             [[4,4],3], [[4,4],9], [[2,2,4,4],3], [[2,2,2,2],15], [[2,2,2,2],45],
             [[3,3,3],26], [[3,3,3],8], [[3,3,3],104],
             [[2,2,2,2,2,2],3], [[2,2,2,2,2,2],7], [[2,2,2,2,2,2],9], [[2,2,2,2,2,2],21], [[2,2,2,2,2,2],63],
             [[3,3,3,3],2], [[3,3,3,3],4], [[3,3,3,3],8], [[3,3,3,3],16], [[3,3,3,3],5], [[3,3,3,3],10], [[3,3,3,3],20],
             [[3,3,3,3],40], [[3,3,3,3],80],
             [[5,5,5],4], [[5,5,5],8], [[5,5,5],24], [[5,5,5],124],
             [[3,3,9],2], [[3,3,9],4], [[3,3,9],8], [[3,3,5,5],8], [[3,3,5,5],24] ] do
  RunDirect(job[1], job[2]);
od;
QUIT;
