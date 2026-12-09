# Second-round referee: Remark 16, "in the cases of orders 100, 147 and 200 the subgroup A is not cyclic".
# For the ten groups named in logs/classA_crosscheck.log, list the abelian normal Hall subgroups A with cyclic G/A.
ids := [[100,11],[100,12],[147,4],[147,5],[200,20],[200,21],[260,9],[260,10],[273,3],[273,4]];
for id in ids do
  G := SmallGroup(id[1], id[2]);
  res := [];
  for N in NormalSubgroups(G) do
    if Size(N) > 1 and Size(N) < Size(G) and Gcd(Size(N), Size(G)/Size(N)) = 1
       and IsAbelian(N) and IsCyclic(G/N) then
      Add(res, [Size(N), AbelianInvariants(N), IsCyclic(N)]);
    fi;
  od;
  Print(id, " ", StructureDescription(G), ": A candidates [size, invariants, cyclic] = ", res, "\n");
od;
QUIT;
