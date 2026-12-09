#############################################################################
##
##  verify_minimality.g
##
##  GAP-only verifier of the certificate for the statement
##
##     (*)  there is no pair of finite groups G, H of order < 288 with
##          G ~5 H and not G ~2 H.
##
##  Definitions.  Gamma_t(G) is the functional digraph x -> x^t on G.
##     G ~5 H : Gamma_t(G) is isomorphic to Gamma_t(H) for every integer t.
##     G ~2 H : one bijection f: G -> H satisfies f(x^t) = f(x)^t for all x, t.
##
##  Run from the directory that contains cert/ and control/ :
##
##        gap -q -A -b verify_minimality.g
##
##  Uses only the GAP kernel/library and the SmallGroups library (no nauty,
##  no other external program, no theorem of the source paper).  The last line
##  of the output is "FINAL RESULT: PASS" or "FINAL RESULT: FAIL".
##
##  What is checked (see README.md for what this does and does not establish):
##
##   (a) COMPLETENESS.  For every non-prime-power n in [2..287] the classes of
##       non-nilpotent groups SmallGroup(n,i) with a common multiset of element
##       orders are recomputed from the library, and the certificate must
##       cover exactly the classes with at least two groups.
##   (b) BIJECTIONS.  Every stored f: G -> R is checked to be a bijection with
##       f(x^t) = f(x)^t for all x in G and all t in [0..exp(G)-1], the powers
##       being computed from the group multiplication.  (x^t depends only on
##       t mod exp(G) and exp(R) = exp(G), so this covers all integers t.)
##   (c) SEPARATION.  For any two representatives R, R' of different
##       ~2-classes of the certificate inside one order-multiset class, a
##       complete isomorphism invariant of Gamma_t is computed for every
##       t in [0..exp-1] and a t with different invariants is printed.
##       If there is none, this is reported loudly and the result is FAIL.
##   (d) POSITIVE CONTROL.  The same code is run on the order-multiset class
##       of SmallGroup(288,610); it must report exactly the pair
##       SmallGroup(288,610), SmallGroup(288,621) as not separated.
##   (0) SELF-TESTS.  Before anything else the canonical form of functional
##       graphs used in (c) is compared with brute-force isomorphism for all
##       maps on at most 6 points.  During (c) every group joined to its
##       representative by a verified bijection must have the same Gamma_t
##       invariants as the representative, and at the end the dictionaries
##       behind the invariant are checked for integrity.
##
#############################################################################

SetPrintFormattingStatus("*stdout*", false);

LIMIT := 288;                       # orders n < LIMIT are examined
CERT_DIR := "cert/";                # cert/o<n>.txt and cert/INDEX.txt
CONTROL := [288, 610, 621];         # positive control
CONTROL_FILE := "control/o288_class610.txt";

WallClock := function()
  if IsBoundGlobal("NanosecondsSinceEpoch") then
    return ValueGlobal("NanosecondsSinceEpoch")();
  fi;
  return fail;
end;
T_WALL0 := WallClock();

#############################################################################
##  parsing of the certificate (plain text, data only -- nothing is executed)
#############################################################################

# a string of 1..6 decimal digits -> integer, anything else -> fail
PInt := function(s)
  if Length(s) = 0 or Length(s) > 6 or not ForAll(s, ch -> ch in "0123456789") then
    return fail;
  fi;
  return Int(s);
end;

FileLines := function(fname)
  local inp, content;
  inp := InputTextFile(fname);
  if inp = fail then return fail; fi;
  content := ReadAll(inp);
  CloseStream(inp);
  return List(SplitString(content, "\n"), line -> SplitString(line, "", " \t\r"));
end;

# Returns fail or the list of order-multiset classes of the file; each class is
#   rec( p2 := [ rec( rep := <id>, bij := [ [ <id>, <f> ], ... ] ), ... ] )
# where f is a list of n integers (images of AsSSortedList(SmallGroup(n,id)) as
# positions in AsSSortedList(SmallGroup(n,rep))).
ReadCertificateFile := function(fname, n)
  local lines, lineno, tok, classes, cur, q, hdr, ended, vals, err, c;
  err := function(msg)
    Print("  CERTIFICATE FORMAT ERROR in ", fname, ", line ", lineno, ": ", msg, "\n");
    return fail;
  end;
  lineno := 0;
  lines := FileLines(fname);
  if lines = fail then return err("cannot read file"); fi;
  classes := []; cur := fail; q := fail; hdr := fail; ended := false;
  for tok in lines do
    lineno := lineno + 1;
    if Length(tok) = 0 or tok[1][1] = '#' then continue; fi;
    if ended then return err("text after END"); fi;
    if tok[1] = "ORDER" then
      if hdr <> fail or Length(tok) <> 6 or tok[3] <> "CLASSES" or tok[5] <> "GROUPS"
         or PInt(tok[2]) <> n or PInt(tok[4]) = fail or PInt(tok[6]) = fail then
        return err("bad ORDER line");
      fi;
      hdr := [PInt(tok[4]), PInt(tok[6])];
    elif hdr = fail then
      return err("missing ORDER line");
    elif tok[1] = "CLASS" then
      if Length(tok) <> 6 or tok[3] <> "GROUPS" or tok[5] <> "P2CLASSES"
         or PInt(tok[2]) <> Length(classes) + 1 or PInt(tok[4]) = fail or PInt(tok[6]) = fail then
        return err("bad CLASS line");
      fi;
      cur := rec(ngroups := PInt(tok[4]), np2 := PInt(tok[6]), p2 := []);
      Add(classes, cur); q := fail;
    elif tok[1] = "REP" then
      if cur = fail or Length(tok) <> 2 or PInt(tok[2]) = fail then
        return err("bad REP line");
      fi;
      q := rec(rep := PInt(tok[2]), bij := []);
      Add(cur.p2, q);
    elif tok[1] = "BIJ" then
      if q = fail or Length(tok) <> n + 4 or tok[4] <> ":" or PInt(tok[2]) = fail
         or PInt(tok[3]) <> q.rep then
        return err("bad BIJ line");
      fi;
      vals := List(tok{[5 .. n + 4]}, PInt);
      if fail in vals then return err("non-numeric entry in BIJ line"); fi;
      Add(q.bij, [PInt(tok[2]), vals]);
    elif tok[1] = "END" then
      if Length(tok) <> 2 or PInt(tok[2]) <> n then return err("bad END line"); fi;
      ended := true;
    else
      return err("unknown line type");
    fi;
  od;
  if hdr = fail or not ended then return err("missing ORDER or END line"); fi;
  if Length(classes) <> hdr[1] then return err("number of CLASS blocks differs from ORDER line"); fi;
  for c in classes do
    if Length(c.p2) <> c.np2 or Sum(List(c.p2, q -> 1 + Length(q.bij))) <> c.ngroups then
      return err("CLASS line disagrees with its REP/BIJ lines");
    fi;
  od;
  if Sum(List(classes, c -> c.ngroups)) <> hdr[2] then
    return err("number of groups differs from ORDER line");
  fi;
  return classes;
end;

#############################################################################
##  (a) classes of non-nilpotent groups of order n by multiset of element orders
#############################################################################

OrderMultisetClasses := function(n)
  local keys, classes, i, G, om, p;
  keys := []; classes := [];
  for i in [1 .. NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if not IsNilpotentGroup(G) then
      om := Collected(List(AsSSortedList(G), Order));
      p := Position(keys, om);
      if p = fail then Add(keys, om); Add(classes, [i]);
      else Add(classes[p], i); fi;
    fi;
  od;
  return classes;       # each class is a strictly increasing list of ids
end;

#############################################################################
##  (b) power tables and the check of one bijection
#############################################################################

# row k = positions in AsSSortedList(G) of x^0, x^1, ..., x^(ord(x)-1) for the
# k-th element x of AsSSortedList(G), G = SmallGroup(n,i)
PowerTable := function(n, i)
  local G, els;
  G := SmallGroup(n, i);
  els := AsSSortedList(G);
  return List(els, x -> List([0 .. Order(x) - 1], k -> PositionSet(els, x^k)));
end;

# f(x^t) = f(x)^t for all x and all t in [0..e-1]; x^t is entry (t mod ord(x)) + 1
# of the row of x
CheckBijection := function(n, f, pwG, pwR, e)
  local k, t, rowG, rowR, lg, lr;
  if Length(f) <> n or Set(f) <> [1 .. n] then return false; fi;
  for k in [1 .. n] do
    rowG := pwG[k]; lg := Length(rowG);
    rowR := pwR[f[k]]; lr := Length(rowR);
    for t in [0 .. e - 1] do
      if f[rowG[(t mod lg) + 1]] <> rowR[(t mod lr) + 1] then return false; fi;
    od;
  od;
  return true;
end;

#############################################################################
##  (c) exact canonical form of a functional graph
#############################################################################

# Exact dictionary: keys are kept in a sorted list and found by binary search
# followed by an equality test; no hashing.  One dictionary of each kind is
# shared by all groups of the whole run, so equal codes <=> equal keys.
NewExactDict := function()
  return rec(keys := [], ids := []);
end;

DictCode := function(d, key)
  local pos;
  pos := PositionSorted(d.keys, key);
  if pos <= Length(d.keys) and d.keys[pos] = key then return d.ids[pos]; fi;
  Add(d.keys, Immutable(key), pos);
  Add(d.ids, Length(d.ids) + 1, pos);
  return Length(d.ids);
end;

TREE_DICT := NewExactDict();    # sorted list of the codes of the children -> code of a rooted tree
FORM_DICT := NewExactDict();    # canonical form of a functional graph -> code

# img: a map [1..n] -> [1..n] given as a list.
# Peel off the vertices that are not on a cycle (repeatedly remove vertices of
# in-degree 0); the code of a removed vertex is the code of the rooted tree
# hanging at it (sorted list of the codes of its preimages).  What remains is a
# permutation; every cycle (v, img(v), img^2(v), ...) becomes the sequence of
# the codes of the trees hanging at its vertices, normalised to its
# lexicographically least rotation.  The canonical form is the sorted list of
# these sequences.  Two functional graphs are isomorphic iff the forms are equal.
FGCanon := function(img)
  local n, deg, kids, removed, stack, v, w, comps, seen, cyc, x, m, best, r, rot;
  n := Length(img);
  deg := ListWithIdenticalEntries(n, 0);
  for v in [1 .. n] do deg[img[v]] := deg[img[v]] + 1; od;
  kids := List([1 .. n], v -> []);
  removed := BlistList([1 .. n], []);
  stack := Filtered([1 .. n], v -> deg[v] = 0);
  while Length(stack) > 0 do
    v := Remove(stack);
    removed[v] := true;
    Sort(kids[v]);
    w := img[v];
    Add(kids[w], DictCode(TREE_DICT, kids[v]));
    deg[w] := deg[w] - 1;
    if deg[w] = 0 then Add(stack, w); fi;
  od;
  comps := [];
  seen := BlistList([1 .. n], []);
  for v in [1 .. n] do
    if not removed[v] and not seen[v] then
      cyc := []; x := v;
      while not seen[x] do
        seen[x] := true;
        Sort(kids[x]);
        Add(cyc, DictCode(TREE_DICT, kids[x]));
        x := img[x];
      od;
      m := Length(cyc);
      best := cyc;
      for r in [2 .. m] do
        rot := Concatenation(cyc{[r .. m]}, cyc{[1 .. r - 1]});
        if rot < best then best := rot; fi;
      od;
      Add(comps, best);
    fi;
  od;
  Sort(comps);
  return comps;
end;

# codes of the canonical forms of Gamma_t, t = 0..e-1, from a power table
GammaSignature := function(pw, e)
  return List([0 .. e - 1], t ->
    DictCode(FORM_DICT, FGCanon(List(pw, row -> row[(t mod Length(row)) + 1]))));
end;

#############################################################################
##  self-test of FGCanon against brute force
#############################################################################

# For every n <= nmax: all n^n maps [1..n] -> [1..n] are sorted into orbits under
# conjugation by Sym(n) (= isomorphism classes of functional graphs, by brute
# force), and the partition by the code of FGCanon must be the same partition.
# Returns [ ok, numbers of classes ]; the numbers must be 1, 3, 7, 19, 47, 130, ...
# (OEIS A001372).
SelfTestFGCanon := function(nmax)
  local ok, counts, n, maps, orbit, norb, S, k, f, g, pi, i, pairs;
  ok := true; counts := [];
  for n in [1 .. nmax] do
    maps := Tuples([1 .. n], n);                 # sorted list of all maps
    orbit := ListWithIdenticalEntries(Length(maps), 0);
    norb := 0;
    S := AsList(SymmetricGroup(n));
    for k in [1 .. Length(maps)] do
      if orbit[k] = 0 then
        norb := norb + 1;
        f := maps[k];
        for pi in S do
          g := [];
          for i in [1 .. n] do g[i^pi] := f[i]^pi; od;
          orbit[PositionSet(maps, g)] := norb;
        od;
      fi;
    od;
    pairs := Set(List([1 .. Length(maps)], k -> [DictCode(FORM_DICT, FGCanon(maps[k])), orbit[k]]));
    if Length(pairs) <> norb or Length(Set(List(pairs, p -> p[1]))) <> norb
       or Length(Set(List(pairs, p -> p[2]))) <> norb then
      ok := false;
    fi;
    Add(counts, norb);
  od;
  return [ok, counts];
end;

#############################################################################
##  verification of one order
#############################################################################

# restrict = 0: all order-multiset classes with at least two groups;
# restrict = i: only the class that contains SmallGroup(n,i)  (positive control)
VerifyOrder := function(n, fname, restrict)
  local res, all, truth, cert, certSets, c, q, b, ids, pw, i, e, sig, reps, a, bb, t0, good;
  res := rec(ok := true, lib := NrSmallGroups(n), nonnil := 0, classes := 0, groups := 0,
             p2 := 0, bij := 0, eqs := 0, cons := 0, sep := 0, unsep := [], witnesses := []);
  all := OrderMultisetClasses(n);
  res.nonnil := Sum(List(all, Length));
  if restrict = 0 then
    truth := Filtered(all, c -> Length(c) >= 2);
  else
    truth := Filtered(all, c -> restrict in c);
  fi;
  res.classes := Length(truth);
  res.groups := Sum(List(truth, Length));
  if not IsExistingFile(fname) then
    if Length(truth) > 0 then
      Print("  COMPLETENESS ERROR: order ", n, " has ", Length(truth),
            " classes to be covered, but there is no file ", fname, "\n");
      res.ok := false;
    fi;
    return res;
  fi;
  cert := ReadCertificateFile(fname, n);
  if cert = fail then res.ok := false; return res; fi;
  certSets := List(cert, c -> Concatenation(List(c.p2, q ->
                Concatenation([q.rep], List(q.bij, b -> b[1])))));
  if Length(Set(Concatenation(certSets))) <> Sum(List(certSets, Length))
     or Length(certSets) <> Length(truth)
     or Set(List(certSets, Set)) <> Set(truth) then
    Print("  COMPLETENESS ERROR: order ", n, ": the classes of ", fname,
          " are not the recomputed order-multiset classes\n");
    res.ok := false;
    return res;
  fi;
  for c in cert do
    ids := Set(Concatenation(List(c.p2, q -> Concatenation([q.rep], List(q.bij, b -> b[1])))));
    pw := [];
    for i in ids do pw[i] := PowerTable(n, i); od;
    e := Lcm(List(pw[ids[1]], Length));
    if ForAny(ids, i -> Lcm(List(pw[i], Length)) <> e) then
      Print("  ERROR: order ", n, ": different exponents inside one class ", ids, "\n");
      res.ok := false;
      continue;
    fi;
    # (b) the bijections
    good := [];
    for q in c.p2 do
      res.p2 := res.p2 + 1;
      for b in q.bij do
        if CheckBijection(n, b[2], pw[b[1]], pw[q.rep], e) then
          res.bij := res.bij + 1;
          res.eqs := res.eqs + n * e;
          Add(good, [b[1], q.rep]);
        else
          Print("  BIJECTION ERROR: order ", n, ": the stored map SmallGroup(", n, ",", b[1],
                ") -> SmallGroup(", n, ",", q.rep, ") is not a power-preserving bijection\n");
          res.ok := false;
        fi;
      od;
    od;
    # (c) codes of the canonical forms of Gamma_t, t = 0..e-1, for all groups of the class
    sig := [];
    for i in ids do sig[i] := GammaSignature(pw[i], e); od;
    # consistency check of the invariant: a verified bijection G -> R is an isomorphism
    # Gamma_t(G) -> Gamma_t(R) for every t, so G and R must have the same forms
    for b in good do
      if sig[b[1]] = sig[b[2]] then
        res.cons := res.cons + 1;
      else
        Print("  INTERNAL ERROR: order ", n, ": SmallGroup(", n, ",", b[1], ") and SmallGroup(", n, ",",
              b[2], ") are joined by a verified bijection but have different Gamma_t invariants\n");
        res.ok := false;
      fi;
    od;
    # separation of the representatives
    reps := List(c.p2, q -> q.rep);
    for a in [1 .. Length(reps)] do
      for bb in [a + 1 .. Length(reps)] do
        t0 := First([0 .. e - 1], t -> sig[reps[a]][t + 1] <> sig[reps[bb]][t + 1]);
        if t0 = fail then
          Add(res.unsep, [n, reps[a], reps[bb]]);
          Print("  !!!!!!!! NOT SEPARATED: SmallGroup(", n, ",", reps[a], ") and SmallGroup(", n, ",",
                reps[bb], ") have identical Gamma_t invariants for all t in [0..", e - 1,
                "] and the certificate contains no power-preserving bijection between them",
                " (they are representatives of different ~2-classes) !!!!!!!!\n");
        else
          res.sep := res.sep + 1;
          Add(res.witnesses, t0);
          Print("  SEP ", n, " ", reps[a], " ", reps[bb], " t=", t0, "\n");
        fi;
      od;
    od;
  od;
  return res;
end;

#############################################################################
##  PART 0: self-test;  PART 1: all orders below LIMIT
#############################################################################

Print("verify_minimality.g -- GAP ", GAPInfo.Version, ", SmallGrp ",
      InstalledPackageVersion("smallgrp"), "\n\n");
Print("PART 0: self-test of the functional-graph canonical form (all maps on n <= 6 points, brute force)\n");
st := SelfTestFGCanon(6);
SELFTEST_OK := st[1] and st[2] = [1, 3, 7, 19, 47, 130];
Print("numbers of isomorphism classes of functional graphs on 1..6 points: ", st[2],
      " (expected [ 1, 3, 7, 19, 47, 130 ]); partition by canonical form = partition by brute force: ",
      st[1], "\n");
if SELFTEST_OK then Print("PART 0 RESULT: PASS\n\n"); else Print("PART 0 RESULT: FAIL\n\n"); fi;

Print("PART 1: non-prime-power orders n in [2..", LIMIT - 1, "]\n");
Print("(SEP n i j t=..: Gamma_t of SmallGroup(n,i) and SmallGroup(n,j) are not isomorphic; t is the smallest such t)\n");

MAIN_OK := true;
TOT := rec(orders := 0, ordersWithClasses := 0, lib := 0, nonnil := 0, classes := 0, groups := 0,
           p2 := 0, bij := 0, eqs := 0, cons := 0, sep := 0, unsep := [], witnesses := []);
PER_ORDER := [];
for n in [2 .. LIMIT - 1] do
  if IsPrimePowerInt(n) then continue; fi;
  r := VerifyOrder(n, Concatenation(CERT_DIR, "o", String(n), ".txt"), 0);
  PER_ORDER[n] := r;
  Print("order ", n, ": ", r.lib, " groups in the library, ", r.nonnil, " non-nilpotent, ",
        r.classes, " order-multiset classes with >= 2 groups (", r.groups, " groups); certificate: ",
        r.p2, " ~2-classes, ", r.bij, " bijections verified, ", r.sep,
        " representative pairs separated, ", Length(r.unsep), " NOT separated");
  if not r.ok then Print("  -- ERRORS"); fi;
  Print("\n");
  if not r.ok or Length(r.unsep) > 0 then MAIN_OK := false; fi;
  # every group is either a representative or the source of exactly one verified bijection
  if r.ok and r.p2 + r.bij <> r.groups then
    Print("  ERROR: order ", n, ": groups <> ~2-classes + verified bijections\n");
    MAIN_OK := false;
  fi;
  TOT.orders := TOT.orders + 1;
  if r.classes > 0 then TOT.ordersWithClasses := TOT.ordersWithClasses + 1; fi;
  TOT.lib := TOT.lib + r.lib; TOT.nonnil := TOT.nonnil + r.nonnil;
  TOT.classes := TOT.classes + r.classes; TOT.groups := TOT.groups + r.groups;
  TOT.p2 := TOT.p2 + r.p2; TOT.bij := TOT.bij + r.bij; TOT.eqs := TOT.eqs + r.eqs;
  TOT.sep := TOT.sep + r.sep; TOT.cons := TOT.cons + r.cons;
  Append(TOT.unsep, r.unsep); Append(TOT.witnesses, r.witnesses);
od;

# consistency of cert/INDEX.txt with what was recomputed and read
INDEX_OK := true;
idx := FileLines(Concatenation(CERT_DIR, "INDEX.txt"));
if idx = fail then
  Print("ERROR: cannot read ", CERT_DIR, "INDEX.txt\n");
  INDEX_OK := false;
else
  idx := Filtered(idx, tok -> Length(tok) > 0 and tok[1][1] <> '#');
  expected := [];
  for n in [2 .. LIMIT - 1] do
    if not IsPrimePowerInt(n) then
      r := PER_ORDER[n];
      Add(expected, List([n, r.classes, r.groups, r.p2, r.bij], String));
    fi;
  od;
  Add(expected, Concatenation(["TOTAL"],
        List([TOT.orders, TOT.classes, TOT.groups, TOT.p2, TOT.bij], String)));
  if idx <> expected then
    Print("ERROR: ", CERT_DIR, "INDEX.txt does not agree with the recomputed counts\n");
    INDEX_OK := false;
  fi;
fi;
if not INDEX_OK then MAIN_OK := false; fi;

Print("\nSUMMARY OF PART 1 (orders < ", LIMIT, ")\n");
Print("non-prime-power orders examined:                      ", TOT.orders, "\n");
Print("groups of these orders in the SmallGroups library:    ", TOT.lib, "\n");
Print("  of which non-nilpotent:                             ", TOT.nonnil, "\n");
Print("orders with an order-multiset class of >= 2 groups:   ", TOT.ordersWithClasses, "\n");
Print("order-multiset classes with >= 2 groups (recomputed): ", TOT.classes, "\n");
Print("groups in these classes (recomputed):                 ", TOT.groups, "\n");
Print("~2-classes in the certificate:                        ", TOT.p2, "\n");
Print("bijections verified:                                  ", TOT.bij, "\n");
Print("equalities f(x^t) = f(x)^t checked:                   ", TOT.eqs, "\n");
Print("members with the same forms as their representative:  ", TOT.cons, " of ", TOT.bij,
      " (consistency check of the invariant)\n");
Print("pairs of representatives separated by some Gamma_t:   ", TOT.sep, "\n");
Print("smallest separating t, [t, number of pairs]:          ", Collected(TOT.witnesses), "\n");
Print("pairs of representatives NOT separated:               ", Length(TOT.unsep), " ", TOT.unsep, "\n");
Print("cert/INDEX.txt consistent with the recomputation:     ", INDEX_OK, "\n");
Print("rooted-tree codes / functional-graph codes in use:    ", Length(TREE_DICT.ids), " / ",
      Length(FORM_DICT.ids), "\n");
if MAIN_OK then
  Print("PART 1 RESULT: PASS -- every pair of non-nilpotent groups of equal non-prime-power order < ",
        LIMIT, " with equal order multisets is either joined by verified power-preserving bijections",
        " or separated by an explicit Gamma_t\n");
else
  Print("PART 1 RESULT: FAIL\n");
fi;

#############################################################################
##  PART 2: positive control at order 288
#############################################################################

Print("\nPART 2: positive control, order ", CONTROL[1], ", order-multiset class of SmallGroup(",
      CONTROL[1], ",", CONTROL[2], ")\n");
r := VerifyOrder(CONTROL[1], CONTROL_FILE, CONTROL[2]);
Print("order ", CONTROL[1], " (one class only): ", r.groups, " groups; certificate: ", r.p2,
      " ~2-classes, ", r.bij, " bijections verified, ", r.sep, " representative pairs separated, ",
      Length(r.unsep), " NOT separated\n");
Print("smallest separating t, [t, number of pairs]: ", Collected(r.witnesses), "\n");
CONTROL_OK := r.ok and r.classes = 1 and r.unsep = [CONTROL];
if CONTROL_OK then
  Print("PART 2 RESULT: AS EXPECTED -- the only pair of representatives not separated is SmallGroup(",
        CONTROL[1], ",", CONTROL[2], "), SmallGroup(", CONTROL[1], ",", CONTROL[3],
        "): identical complete Gamma_t invariants for all t, and no power-preserving bijection",
        " between them in the control certificate\n");
else
  Print("PART 2 RESULT: NOT AS EXPECTED (expected the single unseparated pair ", CONTROL, ", found ",
        r.unsep, ", ok = ", r.ok, ")\n");
fi;

#############################################################################
##  PART 3 (informational, not used for the result): the control pair is not ~2
#############################################################################
# Phi(K) = #{ x in K : |x| = 12, r(x^6) = 84, s(x^4) = 19 }, where
#   r(z) = #{ y : |y| = 4, y^2 = z },   s(a) = #{ y : |y| = 6, y^4 = a }.
# A bijection f with f(x^t) = f(x)^t for all x, t preserves element orders, hence
# r, s and Phi.  Different values of Phi therefore exclude ~2.

PhiInvariant := function(pw)
  local n, ord, r, s, x;
  n := Length(pw);
  ord := List(pw, Length);
  r := ListWithIdenticalEntries(n, 0);
  s := ListWithIdenticalEntries(n, 0);
  for x in [1 .. n] do
    if ord[x] = 4 then r[pw[x][3]] := r[pw[x][3]] + 1; fi;
    if ord[x] = 6 then s[pw[x][5]] := s[pw[x][5]] + 1; fi;
  od;
  return Number([1 .. n], x -> ord[x] = 12 and r[pw[x][7]] = 84 and s[pw[x][5]] = 19);
end;

Print("\nPART 3 (informational): Phi(SmallGroup(", CONTROL[1], ",", CONTROL[2], ")) = ",
      PhiInvariant(PowerTable(CONTROL[1], CONTROL[2])), ", Phi(SmallGroup(", CONTROL[1], ",",
      CONTROL[3], ")) = ", PhiInvariant(PowerTable(CONTROL[1], CONTROL[3])),
      "  (different values: the control pair is not ~2)\n");

#############################################################################

# Integrity of the two exact dictionaries: the keys are strictly sorted (so every binary
# search was carried out on a sorted list and no key occurs twice) and the codes are
# pairwise distinct.  Hence, throughout the run, equal codes <=> equal keys.
DICT_OK := IsSSortedList(TREE_DICT.keys) and IsSSortedList(FORM_DICT.keys)
           and Set(TREE_DICT.ids) = [1 .. Length(TREE_DICT.keys)]
           and Set(FORM_DICT.ids) = [1 .. Length(FORM_DICT.keys)];
Print("\ndictionaries of codes: ", Length(TREE_DICT.keys), " rooted trees, ", Length(FORM_DICT.keys),
      " functional graphs; keys strictly sorted and codes pairwise distinct: ", DICT_OK, "\n");

Print("\nCPU time: ", Runtime(), " ms");
if T_WALL0 <> fail then
  Print("; wall-clock time: ", QuoInt(WallClock() - T_WALL0, 1000000), " ms");
fi;
Print("\n");
if SELFTEST_OK and MAIN_OK and CONTROL_OK and DICT_OK then
  Print("FINAL RESULT: PASS\n");
else
  Print("FINAL RESULT: FAIL\n");
fi;
QUIT;
