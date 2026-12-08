for id in [610, 621] do
  G := SmallGroup(288, id); els := AsList(G);
  z0 := Filtered(els, z -> Order(z) = 2 and Number(els, x -> Order(x) = 4 and x^2 = z) = 84);
  A := Filtered(els, a -> Order(a) = 3 and Number(els, y -> Order(y) = 6 and y^4 = a) = 19);
  C := Centralizer(G, A[1]);
  sq := Collected(List(Filtered(AsList(C), u -> Order(u) = 4), u -> u^2 = z0[1]));
  Print("SmallGroup(288,", id, "): #z0=", Length(z0), " z0 central=", z0[1] in Centre(G),
        "; #a0=", Length(A), " (a0^-1 in list: ", A[1]^-1 in A, ")",
        "; |C(a0)|=", Size(C), " ", StructureDescription(C),
        "; order-4 elements u in C(a0) with u^2=z0 (true/false counts): ", sq, "\n");
od;
QUIT;
