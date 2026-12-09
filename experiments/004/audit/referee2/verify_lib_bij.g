# Second-round referee: re-check, with GAP's own arithmetic, the bijections f_t : SmallGroup(288,610) ->
# SmallGroup(288,621) found by check_lib.py (f_t(x^t) = f_t(x)^t for all x, t = 0..11), and that
# x^t = x^(t mod 12) for all x and -36 <= t <= 36.
Read("lib_bij.g");
G := SmallGroup(288, 610); H := SmallGroup(288, 621);
eG := List(vecG, v -> PcElementByExponents(Pcgs(G), v));
eH := List(vecH, v -> PcElementByExponents(Pcgs(H), v));
Print("element lists reconstructed: ", Length(Set(eG)) = 288 and Length(Set(eH)) = 288, "\n");
ok := true;
for t in [0 .. 11] do
  f := bij[t + 1];
  bijective := Set(f) = [1 .. 288];
  comm := ForAll([1 .. 288], i -> eH[f[Position(eG, eG[i]^t)]] = eH[f[i]]^t);
  Print("t = ", t, ": bijective ", bijective, ", f(x^t) = f(x)^t for all x: ", comm, "\n");
  ok := ok and bijective and comm;
od;
per := ForAll(Concatenation(eG, eH), x -> ForAll([-36 .. 36], t -> x^t = x^(t mod 12)));
Print("x^t = x^(t mod 12) for all x in both groups and -36 <= t <= 36: ", per, "\n");
Print("RESULT: ", ok and per, "\n");
QUIT;
