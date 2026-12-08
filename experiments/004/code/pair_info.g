# usage: set N, I, J before reading
CycInv := function(G)  # multiset over cyclic subgroups C of [ |C|, sorted orders of cyclic subgroups properly containing C ]
  local cs;
  cs := Set(List(AsList(G), x -> Subgroup(G, [x])));
  return SortedList(List(cs, C -> [Size(C), SortedList(List(Filtered(cs, D -> Size(D) > Size(C) and IsSubset(D, C)), Size))]));
end;
G := SmallGroup(N, I); H := SmallGroup(N, J);
Print("G=SmallGroup(",N,",",I,") ", StructureDescription(G), "  H=SmallGroup(",N,",",J,") ", StructureDescription(H), "\n");
Print("nilpotent: ", IsNilpotentGroup(G), " ", IsNilpotentGroup(H), "; exponents ", Exponent(G), " ", Exponent(H), "\n");
Print("same order multiset: ", Collected(List(AsList(G), Order)) = Collected(List(AsList(H), Order)), "\n");
Print("number of cyclic subgroups: ", Length(Set(List(AsList(G), x->Subgroup(G,[x])))), " ", Length(Set(List(AsList(H), x->Subgroup(H,[x])))), "\n");
cg := CycInv(G); ch := CycInv(H);
Print("cyclic-inclusion invariant equal: ", cg = ch, "\n");
dg := Difference(Set(cg), Set(ch)); dh := Difference(Set(ch), Set(cg));
Print("first differing entries (|C|, orders of cyclic overgroups) with multiplicities:\n");
for x in Union(dg, dh){[1..Minimum(4, Length(Union(dg,dh)))]} do
  Print("  ", x, " : G has ", Number(cg, y -> y = x), ", H has ", Number(ch, y -> y = x), "\n");
od;
