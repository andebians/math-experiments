# Zwei erzwungene Ecken statt Fortpflanzung durch Quadrate

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Die Kantenschranke aus [der vorigen Notiz](009_sparse.md) setzt voraus, dass gegenüberliegende Quadratseiten alle Kanten einer Richtung verbinden. Diese Annahme lässt sich für die Konstruktion vermeiden.

**Satz.** Für jedes $k\ge3$ gibt es einen S-primen Graphen der Stufe $k$ mit

$$ N=2^{\lfloor k/2\rfloor}+2^{\lfloor(k-1)/2\rfloor}-1,\qquad M=3(N-1)/2. $$

Er ist ein spannender Teilgraph von [W_k](009_arms.md). Die Knotenzahl bleibt gleich. Für $k\ge6$ liegt die Kantenzahl strikt unter $2N-k$.

## 1. Ein Graph mit zwei ausgezeichneten Enden

Schreibe $C_1$ für eine einzelne Kante mit Enden $s,t$. Für $d\ge2$ nimm zwei Kopien von $C_{d-1}$ in den beiden Schichten des $d$-Würfels. Ihre Enden sind jeweils der leere und der volle Teil in den ersten $d-1$ Koordinaten. Füge nur die beiden Schichtwechsel an diesen Enden hinzu. Die neuen Enden sind der Ursprung $s$ und die gegenüberliegende Ecke $t$ des ganzen Würfels.

Äquivalent liegen zwischen $s$ und $t$ zwei intern disjunkte Arme. Der erste besteht aus $C_{d-1}$ und einer Schlusskante, der zweite aus einer Anfangskante und $C_{d-1}$. Die Enden sind durch einen Weg der Länge $d$ verbunden. Die Kantenzahl erfüllt $e_1=1$ und $e_d=2e_{d-1}+2$, also $e_d=3\cdot2^{d-1}-2$.

## 2. Das Eckenlemma

In jeder injektiven Turmeinbettung von $C_d$ gilt genau eine der folgenden Möglichkeiten.

1. Die Enden liegen auf einer gemeinsamen Gitterlinie. Dann liegt der ganze Graph auf dieser Linie.
2. Die Enden unterscheiden sich in beiden Koordinaten. Dann sind beide weiteren Ecken ihres achsenparallelen Rechtecks durch Knoten des Graphen besetzt.

Für $C_1$ ist das klar. Betrachte einen Arm in der Reihenfolge Teilgraph, Schlusskante, mit den Enden $s,z,t$. Bei umgekehrtem Arm vertausche $s,t$. Teile nach Bedarf die Koordinaten so ein, dass $z,t$ in derselben Zeile liegen. Im Teilgraphen gibt es nach Induktion einen Knoten mit der Spalte von $s$ und der Zeile von $z$. Bei ausgerichteten Teilgraphenden ist dieser Knoten $s$ oder $z$, sonst eine der erzwungenen Ecken.

Bei diagonal liegenden $s,t$ ist dieser Knoten eine innere Ecke des Arms. Der zweite Arm liefert ebenfalls eine innere Ecke. Diese Knoten sind verschieden und die Platzierung ist injektiv, also sind beide Ecken besetzt.

Liegen $s,t$ auf derselben Spalte, wäre der gefundene Knoten an der Stelle von $t$, obwohl $t$ nicht im Teilgraphen dieses Arms liegt. Das ist unmöglich. Liegen $s,t$ in derselben Zeile, liegen dort auch $s,z$. Per Induktion liegt der ganze Arm in der Zeile. Dasselbe gilt für den zweiten Arm. Dies beweist das Lemma unabhängig von der Orientierung der beiden Arme.

## 3. Schluss zur S-Primheit und zur Stufe

Setze $a=\lfloor k/2\rfloor$, $b=\lfloor(k-1)/2\rfloor$. Verklebe $C_a,C_b$ im Ursprung $o$ und verbinde ihre fernen Enden $u,v$ durch die Zusatzkante. Angenommen, $u,v$ liegen in einer Zeile. In beiden Teilgraphen ist die Stelle mit der Spalte von $o$ und dieser Zeile besetzt. Dies folgt in beiden Fällen des Eckenlemmas, auch wenn die Stelle ein Ende ist. Die Teilgraphen haben nur $o$ gemeinsam. Also liegt $o$ ebenfalls auf der Zeile und beide Teilgraphen liegen vollständig darauf. Der Spaltenfall ist symmetrisch.

Die internen Kreisräume der beiden Schichten in $C_d$ werden durch einen zusätzlichen Kreis der Länge $2d$ ergänzt. Dazu benutze je einen Weg der Länge $d-1$ in den Schichten sowie beide Schichtwechsel. Die Dimension wächst gegenüber der Summe der Teildimensionen um eins, und der neue Kreis ist an den Schichtwechseln erkennbar. Induktiv existiert somit eine Kreisbasis mit Längen höchstens $2d$. Für den ganzen Graphen kommt ein Kreis der Länge $a+b+1=k$ hinzu. Wegen $2a,2b\le k$ folgt die obere Stufenschranke.

Die untere Schranke folgt durch Einschränken der Realisierung von $W_k$. Alle $k$ Farben kommen vor, da die beiden Wege zu den fernen Enden alle jeweiligen Richtungen verwenden. Jede verschwindende Kantenteilmenge mit weniger als $k$ Farben verschwindet weiterhin farbweise. Dieselben formalen Geraden schützen die Farben vor dem linearen Abschluss. Schliesslich ist $M=e_a+e_b+1=3(N-1)/2$.

## 4. Vergleich und Kontrollen

| Stufe | Knoten | Alle Würfelkanten samt Zusatzkante | Quadratargument | Eckenlemma |
|---|---:|---:|---:|---:|
| 6 | 11 | 17 | 16 | 15 |
| 7 | 15 | 25 | 23 | 21 |
| 8 | 23 | 45 | 38 | 33 |
| 9 | 31 | 65 | 53 | 45 |
| 10 | 47 | 113 | 84 | 69 |
| 11 | 63 | 161 | 115 | 93 |
| 12 | 95 | 273 | 178 | 141 |

[check_corners.py](check_corners.py) importiert [check_arms.py](check_arms.py). Es prüft die Rekursion bis Dimension 13, die Grössen bis Stufe 17 und sämtliche binären Kantenfärbungen bis auf Farbtausch bis Stufe 6. Die Suche in Dimension drei betrachtet zusätzlich alle 64 Teilgraphen des Würfels mit sämtlichen sechs Polkanten. Für vier der sechs möglichen mittleren Kanten gibt es drei erfolgreiche Auswahlen. Bei weniger als vier gibt es keine.

Der lokale Test betrachtet für jede Färbung die Platzierung durch Zusammenhangskomponenten. Jede andere Platzierung derselben Färbung identifiziert nur weitere Zeilen oder Spalten. Bei zwei vorhandenen Rechteckecken kann eine solche Identifikation die Enden nicht ausrichten, ohne zwei Knoten zusammenzulegen. Einfarbige Platzierungen der hier getesteten zusammenhängenden Graphen sind automatisch ausgerichtet.

Es ist keine allgemeine Minimalität der Kantenzahl bewiesen.
