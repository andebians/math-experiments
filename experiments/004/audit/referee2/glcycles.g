# Second-round referee: cycle types of the conjugacy classes of GL(k,2) acting on F_2^k (all 2^k vectors),
# with class sizes, for k = 2..6.  Used by burnside.py to count GL(k,2)-orbits on multiplicity functions.
fh := OutputTextFile("glcycles.txt", false); SetPrintFormattingStatus(fh, false);
for k in [2 .. 6] do
  G := GL(k, 2);
  V := AsList(GF(2)^k);
  cc := ConjugacyClasses(G);
  tot := 0;
  for c in cc do
    g := Representative(c);
    perm := Permutation(g, V, OnRight);
    ct := CycleLengths(perm, [1 .. Length(V)]);
    WriteLine(fh, Concatenation(String(k), " ", String(Size(c)), " ",
                                JoinStringsWithSeparator(List(ct, String), ",")));
    tot := tot + Size(c);
  od;
  Print("k = ", k, ": |GL| = ", Size(G), ", classes ", Length(cc), ", sum of class sizes ", tot, "\n");
od;
CloseStream(fh);
QUIT;
