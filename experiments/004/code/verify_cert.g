# Independent GAP check of a certificate file: bijections f_t with f_t(x^t) = f_t(x)^t for t = 0..e-1, computed from group multiplication.
G := SmallGroup(CertN, CertG); H := SmallGroup(CertN, CertH);
eG := AsSSortedList(G); eH := AsSSortedList(H); ok := true;
if Exponent(G) <> CertE or Exponent(H) <> CertE then Print("exponent mismatch\n"); ok := false; fi;
for t in [0..CertE-1] do
  f := CertBij[t+1];
  if Set(f) <> [1..CertN] then Print("t=", t, ": not a bijection\n"); ok := false; fi;
  for k in [1..CertN] do
    if Position(eH, eH[f[k]]^t) <> f[Position(eG, eG[k]^t)] then Print("t=", t, " fails at ", k, "\n"); ok := false; break; fi;
  od;
od;
# t ranges over all integers: x^t depends only on t mod exponent (x^Exponent = 1), so t = 0..e-1 suffices.
Print("SmallGroup(", CertN, ",", CertG, ") vs SmallGroup(", CertN, ",", CertH, "): ~5 certificate valid: ", ok, "\n");
