Read("thmC.g");
Read("ids_min.g");
cnt := 0; hits := [];
for x in IDS do
  G := SmallGroup(x[1], x[2]);
  if ClassIDecomp(G) <> fail then cnt := cnt + 1; Add(hits, x); fi;
od;
Print("groups of the certificate: ", Length(IDS), "; of the form A x| B (A abelian, B cyclic, coprime): ", cnt, "\n");
byc := [];
for x in hits do
  pos := PositionProperty(byc, y -> y[1] = x[3]);
  if pos = fail then Add(byc, [x[3], [[x[1], x[2]]]]); else Add(byc[pos][2], [x[1], x[2]]); fi;
od;
Print("order-multiset classes containing >= 2 of them: ", List(Filtered(byc, y -> Length(y[2]) >= 2), y -> y[2]), "\n");
QUIT;
