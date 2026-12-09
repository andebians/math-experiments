# independent check of the referee's remark M2: isomorphism types inside the order-multiset classes
classes := rec();
npres := 0;
for n in [1..400] do
  for a in DivisorsInt(n) do
    b := n / a;
    if Gcd(a, b) = 1 then
      for r in [0..a-1] do
        if (a = 1 and r = 0) or (a > 1 and Gcd(r, a) = 1 and PowerModInt(r, b, a) = 1) then
          npres := npres + 1;
          F := FreeGroup("x", "y");
          x := F.1; y := F.2;
          G := F / [x^a, y^b, y*x*y^-1*x^-r];
          P := Image(IsomorphismPermGroup(G));
          if Size(P) <> n then Print("SIZE PROBLEM ", [a,b,r], "\n"); fi;
          om := Collected(List(Elements(P), Order));
          key := String(om);
          id := IdGroup(P);
          if not IsBound(classes.(key)) then classes.(key) := []; fi;
          AddSet(classes.(key), id);
        fi;
      od;
    fi;
  od;
od;
keys := RecNames(classes);
Print("presentations: ", npres, "\n");
Print("order-multiset classes: ", Length(keys), "\n");
Print("isomorphism types: ", Sum(keys, k -> Length(classes.(k))), "\n");
for k in keys do
  if Length(classes.(k)) > 1 then Print("class with several isomorphism types: ", classes.(k), "\n"); fi;
od;
QUIT;
