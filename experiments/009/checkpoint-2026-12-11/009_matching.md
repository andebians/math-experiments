# Exakte Kantenzahl bei gegebener Knotenzahl

Experiment 009 · 12. Dezember 2026 · Nachtrag zur [Eckenkonstruktion](009_corners.md)

Die am Ende der vorigen Notiz offengelassene Frage der Kantenminimalität bei **festem N** lässt sich durch einen bekannten Satz entscheiden.

**Lemma.** Jeder S-prime Graph mit mindestens drei Knoten ist matching-immun.

Ein Matching-Schnitt ist eine nichttriviale Aufteilung der Knoten in zwei Teile, bei der die Kanten zwischen den Teilen ein Matching bilden. Gäbe es einen solchen Schnitt, platziere die Teile in zwei verschiedenen Zeilen eines Gitters. Gib den beiden Enden jeder Schnittkante eine gemeinsame Spalte, für jede Schnittkante eine eigene. Jeder noch unplatzierte Knoten erhält eine frische Spalte. Die Platzierung ist injektiv, da die Schnittkanten ein Matching bilden. Alle inneren Kanten liegen in Zeilen, alle Schnittkanten in Spalten. Bei mindestens drei Knoten kommen mindestens zwei Spalten vor. Dies widerspricht der S-Primheit.

**Externer Satz.** Für matching-immune Graphen auf $N$ Knoten gilt $M\ge\lceil3(N-1)/2\rceil$. Siehe P. Bonsma, A. M. Farley und A. Proskurowski, [Extremal graphs having no matching cuts](https://ix.cs.uoregon.edu/~andrzej/pubs/JGT2010abc.pdf), Zusammenfassung und Einleitung. Die Arbeit charakterisiert die Gleichheitsfälle als ABC-Graphen. Wir verwenden nur die untere Schranke.

**Folgerung.** Für jedes $k\ge3$ und $N=2^{\lfloor k/2\rfloor}+2^{\lfloor(k-1)/2\rfloor}-1$ ist die minimale Kantenzahl eines S-primen Graphen der Stufe $k$ mit genau $N$ Knoten gleich $3(N-1)/2$. Denn $N$ ist ungerade und die Eckenkonstruktion erreicht die allgemeine Untergrenze. Sie ist damit auch unter sämtlichen S-primen Graphen dieser Ordnung kantenminimal. Nach Löschen einer beliebigen Kante entsteht ein Graph mit Matching-Schnitt.

Für Stufe 7 sind dies 21 Kanten auf 15 Knoten. Offen bleibt, ob ein S-primer Graph der Stufe 7 auf weniger als 15 Knoten existiert. Die Schranke für Matching-Schnitte selbst ist ein Literaturresultat. Die Anwendung setzt die Beweise für S-Primheit und Stufe aus der Eckennotiz voraus.
