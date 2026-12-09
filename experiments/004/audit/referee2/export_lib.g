# Second-round referee: export SmallGroup(288,610) and SmallGroup(288,621) (elements as exponent vectors with
# respect to Pcgs(G), multiplication table, GAP-computed power maps x -> x^t for t = 0..11), and a GAP-internal
# computation of the invariant of the proof of Theorem 1(b) with u = 3.
ExportGroup := function(G, fname)
  local elms, N, fh, pcgs, x, row, t;
  elms := AsSSortedList(G); N := Length(elms);
  pcgs := Pcgs(G);
  fh := OutputTextFile(fname, false); SetPrintFormattingStatus(fh, false);
  WriteLine(fh, String(N));
  for x in elms do
    WriteLine(fh, JoinStringsWithSeparator(List(ExponentsOfPcElement(pcgs, x), String), " "));
  od;
  WriteLine(fh, String(Position(elms, One(G)) - 1));
  for x in elms do
    row := List(elms, y -> Position(elms, x * y) - 1);
    WriteLine(fh, JoinStringsWithSeparator(List(row, String), " "));
  od;
  for t in [0 .. 11] do
    WriteLine(fh, JoinStringsWithSeparator(List(elms, x -> String(Position(elms, x^t) - 1)), " "));
  od;
  CloseStream(fh);
end;

InvariantB := function(G, u)
  local elms, N, r, x, p, rmax, w0, S, R, m;
  m := 3;
  elms := AsSSortedList(G); N := Length(elms);
  r := List(elms, w -> 0);
  for x in elms do p := Position(elms, x^2); r[p] := r[p] + 1; od;
  rmax := Maximum(r);
  w0 := elms[Position(r, rmax)];
  S := Filtered([1 .. N], i -> r[i] = 4 * m and elms[i]^u = w0);
  R := Collected(List(S, i -> r[Position(elms, elms[i]^2)]));
  return rec(rmax := rmax, nrmax := Number(r, v -> v = rmax), ordw0 := Order(w0), centralw0 := w0 in Centre(G),
             sizeS := Length(S), R := R);
end;

for id in [610, 621] do
  G := SmallGroup(288, id);
  Print("SmallGroup(288,", id, "): exponent ", Exponent(G), ", order statistics ",
        Collected(List(AsSSortedList(G), Order)), "\n");
  for u in [3, 9, -3] do
    Print("  invariant of the proof of Theorem 1(b), u = ", u, ": ", InvariantB(G, u), "\n");
  od;
  ExportGroup(G, Concatenation("lib_288_", String(id), ".txt"));
od;
QUIT;
