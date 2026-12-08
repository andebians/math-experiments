import BoxFamily.Core
import BoxFamily.Main
import BoxFamily.Audit

/-!
# BoxFamily

Root module of the Lean package accompanying the manuscript *Infinitely many squarefree volumes
with nonunique minimum-surface integral boxes*.

* `BoxFamily.Core`: the kernel computation `chk_all` and the combinatorial core `minimality`.
* `BoxFamily.Main`: the bridge to the definitions of
  `FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`; the theorems `main_theorem`
  (Theorem 2.1 of the manuscript) and `repo_statement_false`.
* `BoxFamily.Audit`: prints the axioms used by the main statements.
-/
