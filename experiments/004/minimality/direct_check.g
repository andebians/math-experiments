# direct_check.g -- optional second check of the stored bijections (GAP only).
#
# Deliberately written differently from verify_minimality.g: no power tables, no
# reduction of t.  Every BIJ line of cert/o<n>.txt (n < 288) and of the control
# file is read with a minimal parser and tested directly on group elements:
#
#     f(x^t) = f(x)^t   for all x in G and all integers t in [-exp(G) .. 2*exp(G)].
#
# It checks nothing else (no completeness, no separation); it is a cross-check of
# part (b) of the verifier, not a replacement.  Run from this directory:
#
#     gap -q -A -b direct_check.g

SetPrintFormattingStatus("*stdout*", false);

BijLines := function(fname)
  local inp, content, res, line, tok;
  res := [];
  if not IsExistingFile(fname) then return res; fi;
  inp := InputTextFile(fname); content := ReadAll(inp); CloseStream(inp);
  for line in SplitString(content, "\n") do
    tok := SplitString(line, " ");
    if Length(tok) > 4 and tok[1] = "BIJ" then
      Add(res, [Int(tok[2]), Int(tok[3]), List(tok{[5 .. Length(tok)]}, Int)]);
    fi;
  od;
  return res;
end;

DirectCheck := function(n, fname)
  local res, e, G, R, f, eG, eR, ex, ok, k, x, y, t;
  res := [0, 0, 0];                      # valid, invalid, equalities tested
  for e in BijLines(fname) do
    G := SmallGroup(n, e[1]); R := SmallGroup(n, e[2]); f := e[3];
    eG := AsSSortedList(G); eR := AsSSortedList(R); ex := Exponent(G);
    ok := Exponent(R) = ex and Length(f) = n and Set(f) = [1 .. n];
    if ok then
      for k in [1 .. n] do
        x := eG[k]; y := eR[f[k]];
        for t in [-ex .. 2 * ex] do
          if eR[f[Position(eG, x^t)]] <> y^t then ok := false; fi;
        od;
      od;
      res[3] := res[3] + n * (3 * ex + 1);
    fi;
    if ok then res[1] := res[1] + 1;
    else res[2] := res[2] + 1; Print("INVALID: order ", n, ", ", e[1], " -> ", e[2], "\n"); fi;
  od;
  return res;
end;

tot := [0, 0, 0];
for n in [2 .. 287] do
  tot := tot + DirectCheck(n, Concatenation("cert/o", String(n), ".txt"));
od;
Print("cert/: ", tot[1], " bijections valid, ", tot[2], " invalid (", tot[3],
      " equalities f(x^t) = f(x)^t, t in [-exp..2exp], on group elements)\n");
ctl := DirectCheck(288, "control/o288_class610.txt");
Print("control/: ", ctl[1], " bijections valid, ", ctl[2], " invalid (", ctl[3], " equalities)\n");
if tot[2] = 0 and ctl[2] = 0 and tot[1] = 683 and ctl[1] = 1 then
  Print("DIRECT CHECK: PASS\n");
else
  Print("DIRECT CHECK: FAIL\n");
fi;
QUIT;
