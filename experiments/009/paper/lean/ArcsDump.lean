/-
Prints the formal edge list `Bridge.arcs k` of G_k for 3 <= k <= 10, one
oriented edge per line, each vertex as (mask of arm A)|(mask of arm B).
Used by lean/verify_arcs.sh, which compares the output with an independent
implementation of Definitions 3.1 and 3.3 (checks/compare_arcs.py).
This file is a test, not part of any proof.
-/
import Main
open Bridge

def maskBits : (xs : List Int) → Mask xs → List Nat
  | [], _ => []
  | _ :: xs, (b, t) => (if b then 1 else 0) :: maskBits xs t

def dump (k : Nat) : List String :=
  (arcs k).map fun e =>
    s!"{maskBits _ e.1.val.1}|{maskBits _ e.1.val.2} -> {maskBits _ e.2.val.1}|{maskBits _ e.2.val.2}"

#eval do
  for k in [3,4,5,6,7,8,9,10] do
    IO.println s!"k={k}"
    for s in dump k do
      IO.println s
