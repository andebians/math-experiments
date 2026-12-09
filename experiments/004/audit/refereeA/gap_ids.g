# Referee A -- item 3: identify G_B, H_B (B = C3) from the presentation in Section 3 of the note.
# Own script; nothing is read from gap or code.
MakeFam := function(which, m)
  local F, c, k1, k2, t, a1, a2, rels;
  F := FreeGroup("c","k1","k2","t","a1","a2");
  c := F.1; k1 := F.2; k2 := F.3; t := F.4; a1 := F.5; a2 := F.6;
  # K0 = <c> x <k1> x <k2> = C4 x C2 x C2, tau an involution acting on K0
  rels := [ c^4, k1^2, k2^2, Comm(c,k1), Comm(c,k2), Comm(k1,k2), t^2, t*k1*t^-1*k1^-1 ];
  if which = "G" then      # tau_G: c -> c k1, k1 -> k1, k2 -> k2 c^2
    Append(rels, [ t*c*t^-1*(c*k1)^-1, t*k2*t^-1*(k2*c^2)^-1 ]);
  else                     # tau_H: c -> c, k1 -> k1, k2 -> k2 k1
    Append(rels, [ t*c*t^-1*c^-1, t*k2*t^-1*(k2*k1)^-1 ]);
  fi;
  # A = Z/m x Z/m, q.(a1,a2) = (s1(q) a1, s2(q) a2);
  # s1 = (-1)^i, s2 = (-1)^(i+e):  c -> (-,-), k1,k2 -> (+,+), tau -> (+,-)
  Append(rels, [ a1^m, a2^m, Comm(a1,a2),
     c*a1*c^-1*a1, c*a2*c^-1*a2,
     Comm(k1,a1), Comm(k1,a2), Comm(k2,a1), Comm(k2,a2),
     Comm(t,a1), t*a2*t^-1*a2 ]);
  return F/rels;
end;
for m in [1,3,5,7] do
  for w in ["G","H"] do
    G := MakeFam(w, m);
    P := Image(IsomorphismPermGroup(G));
    Print(w, "_B, B = Z/", m, ": order ", Size(P), " (expected ", 32*m^2, "), IdGroup = ", IdGroup(P),
          ", exponent ", Exponent(P), "\n");
    if m = 3 then
      Print("   structure: ", StructureDescription(P), "; derived length ", DerivedLength(P),
            "; supersolvable: ", IsSupersolvableGroup(P), "\n");
      # direct decompositions: pairs of normal subgroups N1, N2 with N1 meet N2 = 1 and |N1||N2| = |G|
      ns := Filtered(NormalSubgroups(P), N -> Size(N) > 1 and Size(N) < Size(P));
      dec := [];
      for N1 in ns do for N2 in ns do
        if Size(N1) <= Size(N2) and Size(N1)*Size(N2) = Size(P) and Size(Intersection(N1,N2)) = 1 then
          Add(dec, [Size(N1), Size(N2)]);
        fi;
      od; od;
      Print("   non-trivial direct decompositions (orders of the factors): ", dec, "\n");
    fi;
  od;
od;
Print("Q_H = C4 x D8 ?  IdGroup(C4 x D8) = ", IdGroup(DirectProduct(CyclicGroup(4), DihedralGroup(8))), "\n");
Print("SmallGroup(288,610) ~ SmallGroup(288,621) ? ", IsomorphismGroups(SmallGroup(288,610), SmallGroup(288,621)) <> fail, "\n");

# the example after Theorem C: (C5 x C13) : C4 with faithful action on both factors
ou := function(G) return Collected(List(Elements(G), Order)); end;
for i in [1..NrSmallGroups(260)] do
  G := SmallGroup(260, i);
  S5 := SylowSubgroup(G,5); S13 := SylowSubgroup(G,13); S2 := SylowSubgroup(G,2);
  Print("260,", i, ": ", StructureDescription(G), "; Sylow 2 cyclic: ", IsCyclic(S2),
        "; |C_S2(S5)| = ", Size(Centralizer(S2,S5)), ", |C_S2(S13)| = ", Size(Centralizer(S2,S13)),
        "; ou = ", ou(G), "\n");
od;
QUIT;
