# Family A as finitely presented groups; identification for m = 3 and structural properties.
MakeFam := function(m, variant)
  local F, a1, a2, c, k1, k2, t, rels, G;
  F := FreeGroup("a1", "a2", "c", "k1", "k2", "t");
  a1 := F.1; a2 := F.2; c := F.3; k1 := F.4; k2 := F.5; t := F.6;
  rels := [ a1^m, a2^m, Comm(a1, a2), c^4, k1^2, k2^2, t^2, Comm(c, k1), Comm(c, k2), Comm(k1, k2),
            c*a1*c^-1*a1, c*a2*c^-1*a2, Comm(k1, a1), Comm(k1, a2), Comm(k2, a1), Comm(k2, a2),
            Comm(t, a1), t*a2*t^-1*a2, t*k1*t^-1*k1^-1 ];
  if variant = "G" then
    Append(rels, [ t*c*t^-1*(c*k1)^-1, t*k2*t^-1*(k2*c^2)^-1 ]);
  else
    Append(rels, [ t*c*t^-1*c^-1, t*k2*t^-1*(k2*k1)^-1 ]);
  fi;
  G := F / rels;
  return Image(IsomorphismPermGroup(G));
end;
for m in [3, 5, 7, 9, 15] do
  for v in ["G", "H"] do
    G := MakeFam(m, v);
    Print("m=", m, " variant ", v, ": order ", Size(G), " (32m^2 = ", 32*m^2, ")");
    if m = 3 then Print("  IdGroup = ", IdGroup(G)); fi;
    Print("  metabelian: ", IsAbelian(DerivedSubgroup(G)), "  supersolvable: ", IsSupersolvableGroup(G),
          "  derived length ", DerivedLength(G), "  |Z(G)| = ", Size(Center(G)), "\n");
  od;
od;
QUIT;
