# Power-map invariant distinguishing SmallGroup(288,610) and SmallGroup(288,621).
# r(z) = #{x : x^2 = z, Order(x) = 4}            (square roots of order 4 of an involution z)
# s(a) = #{y : y^4 = a, Order(y) = 6}            (for a of order 3; equals #involutions commuting with a)
# Phi(G) = #{x : Order(x) = 12, r(x^6) = 84, s(x^4) = 19}
# Any bijection f with f(x^t) = f(x)^t for all x, t preserves orders, r, s, hence Phi.
Inv := function(G)
  local els, r, s, x;
  els := AsList(G);
  r := z -> Number(els, x -> Order(x) = 4 and x^2 = z);
  s := a -> Number(els, y -> Order(y) = 6 and y^4 = a);
  return rec(
    r_values := Collected(List(Filtered(els, z -> Order(z) = 2), r)),
    s_values := Collected(List(Filtered(els, a -> Order(a) = 3), s)),
    Phi := Number(els, x -> Order(x) = 12 and r(x^6) = 84 and s(x^4) = 19),
    order12_profile := Collected(List(Filtered(els, x -> Order(x) = 12), x -> [r(x^6), s(x^4)])));
end;
for id in [610, 621] do
  G := SmallGroup(288, id);
  Print("SmallGroup(288,", id, ") = ", StructureDescription(G), "\n", Inv(G), "\n");
  z := Filtered(AsList(G), z -> Order(z) = 2 and Number(AsList(G), x -> Order(x)=4 and x^2=z) = 84);
  a := Filtered(AsList(G), a -> Order(a) = 3 and Number(AsList(G), y -> Order(y)=6 and y^4=a) = 19);
  Print("  special involutions: ", Length(z), " central? ", List(z, x -> x in Centre(G)), "\n");
  Print("  special order-3 elements: ", Length(a), " central? ", List(a, x -> x in Centre(G)), "  |Z(G)|=", Size(Centre(G)), "\n");
  Print("  C_G(z) structure: ", List(z, x -> StructureDescription(Centralizer(G, x))), "\n");
  Print("  C_G(a) structure: ", List(a, x -> StructureDescription(Centralizer(G, x))), "\n");
od;
QUIT;
