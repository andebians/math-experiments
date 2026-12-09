# Referee A -- independent recount of the numbers quoted after the minimality theorem.
OU := function(G)
  local res, c, cl;
  res := List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]);
  Sort(res);
  cl := [];
  for c in res do
    if Length(cl) > 0 and cl[Length(cl)][1] = c[1] then
      cl[Length(cl)][2] := cl[Length(cl)][2] + c[2];
    else Add(cl, ShallowCopy(c)); fi;
  od;
  return cl;
end;
norders := 0; ngroups := 0; nnonnil := 0; nclasses := 0; nclassorders := 0; ningroups := 0; npairsSameClass := 0;
classorders := [];
for n in [2..287] do
  if IsPrimePowerInt(n) then continue; fi;
  norders := norders + 1;
  ngroups := ngroups + NrSmallGroups(n);
  keys := []; cnt := [];
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if not IsNilpotentGroup(G) then
      nnonnil := nnonnil + 1;
      o := OU(G);
      pos := Position(keys, o);
      if pos = fail then Add(keys, o); Add(cnt, 1); else cnt[pos] := cnt[pos] + 1; fi;
    fi;
  od;
  big := Filtered(cnt, c -> c >= 2);
  if Length(big) > 0 then
    Add(classorders, n);
    nclasses := nclasses + Length(big);
    ningroups := ningroups + Sum(big);
  fi;
od;
Print("non-prime-power orders below 288: ", norders, "\n");
Print("groups of these orders: ", ngroups, "; non-nilpotent: ", nnonnil, "\n");
Print("order-multiset classes with >= 2 non-nilpotent groups: ", nclasses, " in ", Length(classorders),
      " orders, containing ", ningroups, " groups\n");
Print("orders: ", classorders, "\n");
QUIT;
