# Einzelkanten, Kontraktion und lange Kreise

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Bei vielen Rahmen mit nur einer Kante ist die Bedingung aus [der Notiz zu proportionalen Koordinaten](009_parallel.md) nicht unmittelbar verfügbar. Hier hilft ein separates Argument. Es benutzt keine Rangschranke.

## 1. Aussage

Fixiere eine Realisierung und einen festgefahrenen Zustand wie in [der Wachstumsnotiz](009_growth.md), §2.1, für Stufe mindestens $k$. Der Graph $G$ sei S-prim. Schreibe $F$ für die Menge aller Kanten, deren Rahmen genau eine Kante enthält. Sei $F\ne\varnothing$ und sei $b$ eine obere Schranke für die Anzahl der **aktiven Mehrkantenrahmen** auf jedem einfachen Kreis, der mindestens eine Kante aus $F$ enthält. Aktiv heisst, dass die orientierte Summe des Rahmens auf dem Kreis nicht null ist.

Setze $g=k-b$. Für $g\ge37$ gilt mit $n=|V(G)|$

$$
n\ge M_3(g)=
\begin{cases}
3\cdot 2^r-2 & g=2r+1,\\
2^{r+1}-2 & g=2r.
\end{cases}
$$

Insbesondere folgt für $b=o(k)$ die untere Schranke $2^{k/2-o(k)}$. Es genügt, dass es insgesamt $o(k)$ Mehrkantenrahmen gibt. Die lokale Form berücksichtigt auch Fälle mit vielen solchen Rahmen, wenn auf einem relevanten Kreis jeweils nur wenige aktiv sind.

## 2. Ein Quotient mit grosser Taillenweite

Kontrahiere die Zusammenhangskomponenten von $(V(G),E(G)\setminus F)$, isolierte Knoten eingeschlossen. Behalte zunächst sämtliche Kanten aus $F$ mit ihren Identitäten. Der Quotient sei $H$.

Jeder einfache Kreis des Quotienten, auch eine Schleife oder ein Zweierkreis aus parallelen Kanten, lässt sich zu einem einfachen Kreis von $G$ anheben. Verbinde in jeder besuchten Komponente die Ankunfts- und Abgangspunkte durch einen einfachen inneren Weg, bei gleichen Punkten durch den leeren Weg. Kein innerer Weg trifft einen anderen. Der ursprüngliche Graph ist einfach.

Auf diesem Kreis ist jede benutzte Einzelkante eine eigene nichtverschwindende Koordinate von $D(C)$. Wegen §2.1 der Wachstumsnotiz hat der Kreis mindestens $k$ aktive Rahmen, davon höchstens $b$ ausserhalb von $F$. Der Quotientenkreis hat also mindestens $g$ Kanten. Somit ist $H$ einfach und hat Taillenweite mindestens $g$. Er enthält einen Kreis, denn jede Brücke von $H$ wäre eine Brücke von $G$. Ein zusammenhängender S-primer Graph auf mindestens drei Knoten hat keine Brücke. Sonst lege die zwei Seiten in getrennte Zeilen und verwende nur für die Brückenenden dieselbe Spalte.

## 3. Zwei Wälder mit kleinem Durchmesser sind ausgeschlossen

Angenommen, die Kanten von $H$ zerfallen in einen roten und einen blauen Wald, jeweils mit Komponentendurchmesser höchstens 18. Beide Farben treten auf, da $H$ einen Kreis enthält. Übertrage die Färbung auf $F$ und färbe alle kontrahierten Kanten blau.

Zwei verschiedene Knoten, die in $G$ sowohl rot als auch blau verbunden sind, können nicht in derselben kontrahierten Komponente liegen. Denn ein einfacher roter Weg projiziert sich zu einem nichtleeren Kantenzug ohne Kantenwiederholung im roten Wald, also zu einem einfachen Weg mit verschiedenen Enden. Liegen die beiden Knoten in verschiedenen Komponenten, wären ihre Bilder in $H$ durch einen roten und einen blauen Weg von jeweils höchstens 18 Kanten verbunden. Der blaue Weg folgt nach Entfernen von Wiederholungen aus der Projektion der blauen Verbindung. Die beiden Wege haben keine gemeinsame Kante. Ihre Vereinigung enthält einen Kreis der Länge höchstens 36, ein Widerspruch.

Die Zuordnung eines Knotens zum Paar seiner roten und blauen Zusammenhangskomponenten wäre somit eine nichttriviale Turmeinbettung. Dies widerspricht der S-Primheit. Hier wird keine S-Primheit des Quotienten vorausgesetzt.

## 4. Von der Waldzerlegung zur Knotenzahl

Angenommen, jeder nichtleere Teilgraph $J$ von $H$ hätte Durchschnittsgrad kleiner als drei. Für $v=|V(J)|$ und $e=|E(J)|$ gilt dann $6v-4e-1\ge0$ wegen Ganzzahligkeit. Dies ist die Bedingung aus Definition 1.8 bei Mies und Moore für die Parameter $(1,2)$. Es gilt auch $e\le2(v-1)$, für $v\ge4$ wegen $e<3v/2$ und sonst wegen Einfachheit.

Nach [Mies und Moore, Satz 1.10](https://arxiv.org/abs/2403.05178) wäre $H$ die Vereinigung zweier Wälder, von denen einer höchstens zwei Kanten je Komponente hat. Dieser Wald ist ein Sternwald. Nach [Merker und Postle, Satz 1.5](https://arxiv.org/abs/1608.05352) gibt es damit eine Zerlegung in zwei Wälder mit Komponentendurchmesser höchstens 18. Das ist nach §3 ausgeschlossen.

Also besitzt $H$ einen Teilgraphen mit Durchschnittsgrad mindestens drei. Auf ihn ist [Alon, Hoory und Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf) mit Gradparameter drei und Taillenweite mindestens $g$ anwendbar. Die ungerade Schranke ist $1+3\sum_{i=0}^{r-1}2^i$, die gerade $2\sum_{i=0}^{r-1}2^i$. Damit folgt §1.

## 5. Folgerung für die Suche

Ohne Rahmenkalkül ergibt §3 direkt für jeden S-primen Graphen mit endlicher Taillenweite $g\ge37$ dieselbe Schranke. Setze dazu $H=G$ und kontrahiere nichts.

Für eine hypothetische Folge mit $n\le 2^{(1/2-\varepsilon)k}$, festem $0<\varepsilon<1/2$ und $k\to\infty$ folgt aus §1, dass entweder keine Einzelkante übrig ist oder auf mindestens einem Kreis durch eine Einzelkante mindestens $2\varepsilon k-O(1)$ Mehrkantenrahmen aktiv sind. Sonst wäre der Quotient zu gross. Der Fall ganz ohne Einzelkanten bleibt von diesem Argument unberührt.

Dies ist eine Anwendung dreier externer Sätze. Die hier verwendeten Stellen wurden im Text der Arbeiten nachgeschlagen. Die Beweise der externen Sätze wurden nicht neu überprüft. [check_girth.py](check_girth.py) prüft kleine Fälle des Hebungsarguments und die ganzzahligen Schwellen, keine asymptotische Aussage.
