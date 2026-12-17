"""Rebuild the standalone joint article from the two companion sources."""
from pathlib import Path

out = Path(__file__).resolve().parent
def read(number):
    return (out.parent / number / "note.tex").read_text(encoding="utf-8")

x, y = read("011"), read("014")
front = y[:y.index(r"\title{")] + r"""\title{Reconstruction from two power maps in finite groups\\[4pt]
\large Coprime abelian factors, affine classification and exact witness counts}
\author{Math Experiments, 011 and 014\thanks{Working draft 5.
Prepared with AI assistance under human direction. Formal scope,
review history and reproducible checks are recorded in the repository.}}
\date{17 December 2026}
\begin{document}
\maketitle
\begin{abstract}
We study when a common bijection intertwining two power maps
forces the existence of a bijection intertwining every integer power.
For split extensions of finite abelian groups of coprime orders
with matching factor orders, the radicals of those two orders suffice.
To recover the complement we count assignments of rooted trees.
At each prime $r$, branching away from the root is bounded by
the larger rank of the two Sylow $r$-subgroups after taking $r$-th
powers. We then construct a family with elementary abelian Sylow
subgroups for which the individual power graphs all agree, whereas
simultaneous equivalence is exactly affine equivalence of marker sets.
We count the witnessing bijections and determine the asymptotic
fraction that intertwine all powers. Together these results locate
pairwise tests between individual power graphs and group isomorphism
on this class.
\end{abstract}

"""
a = y[y.index(r"\section{The question}"):y.index(r"\section{The hierarchy")]
a = a.replace(r"\section{Proof of", r"""For orientation, let $\sim_1$ denote isomorphism and $\sim_5$
agreement for each exponent separately. Our conclusions on this
class are
\[
 \sim_1\ \subsetneq\ \sim_2\ =\ \sim_5^{(2)}\ \subsetneq\ \sim_5 .
\]
Theorem~\ref{main} and the reduction of Section~3 give the equality.
Theorem~\ref{imagebound} bounds the tests for the complement.
Theorem~\ref{markers} supplies the strict inclusion on the right.
The last section gives the example on the left. Both examples have
elementary abelian Sylow subgroups.

\section{Proof of""")
b = x[x.index(r"\section{The family"):x.index(r"\begin{thebibliography}")]
b = b.replace("{main}", "{markers}").replace(r"\section{The family and its classification}",r"""\section{A marker family with elementary abelian Sylow subgroups}

We now specialise to elementary abelian factors of distinct prime
exponents. The fixed pair from Theorem~\ref{main} becomes $p,q$.
This leaves two questions. How much information can be lost by
allowing separate witnesses, and how many witnesses of the pair
already work for all exponents? We answer both in a diagonal family.
The notation $A,B$ now refers to the following factors.""")
c = y[y.index(r"\section{The hierarchy"):]
c = c.replace("the\ncompanion Experiment~011",r"Theorem~\ref{markers}")
c = c.replace(r"\begin{thebibliography}",r"""\paragraph{Reproducibility.}
The joint Lean entry point imports the proofs from both parts.
The two-power implication, bounded complement test, degree-histogram
lemma and closed product are kernel-checked. The change of Hall
presentation, identification of equal degree histograms for the
marker family, orbit enumeration, asymptotic expansion and assembly
of the final hierarchy use the written arguments above. The
repository lists the exact hypotheses for each formal statement.
\url{https://github.com/andebians/math-experiments/tree/main/experiments/011-014}

\begin{thebibliography}""")
(out / "note.tex").write_text(front + a + b + c, encoding="utf-8")
