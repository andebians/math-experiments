# Wie viele Knoten braucht Stufe k?

Experiment 009 · 11. Dezember 2026 · Beweisentwurf

Wir verwenden den [Rahmenkalkül aus NOTE.md, §12.1](../NOTE.md). Entscheidend ist, dass auf einem einfachen Kreis die **nichtverschwindenden** Rahmensummen gezählt werden. Die minimale Grösse einer verschwindenden Gruppe ist massgeblich, nicht die Zahl der im Kreis vorkommenden Kanten. Der lineare Abschluss ist der aus §12.1.

## 1. Ergebnis

Sei $f(k)$ die kleinste Knotenzahl eines endlichen einfachen zusammenhängenden S-primen Graphen der Stufe genau $k$. S-prim bedeutet hier, dass jede injektive Platzierung in einem Zeilen-Spalten-Gitter, in der benachbarte Knoten eine Koordinate gemeinsam haben, vollständig in einer Zeile oder Spalte liegt. Die Stufe ist das Maximum über die Realisierungen und alle endlichen Primzahlmengen. Für $k\ge3$ und $r=\lfloor(k-1)/2\rfloor$ gilt

$$
\boxed{\quad 2^{r-1}\le m(r,2)\le {f(k)\choose 2},\qquad
f(k)\le 2^{\lfloor k/2\rfloor-1}+2^{\lceil k/2\rceil}-1.\quad}
$$

Hier bezeichnet $m(r,2)$ die minimale Kantenzahl eines nicht zweifärbbaren $r$-uniformen Hypergraphen. Eine gültige Zweifärbung hat keine monochromatische Hyperkante. Insbesondere ist

$$ f(k)=2^{\Theta(k)}. $$

Dies entscheidet die Frage linear versus exponentiell. Die Konstante im Exponenten bleibt offen. Die untere Schranke gilt sogar für jeden S-primen Graphen der Stufe **mindestens** $k$. Sie liefert für $n$ Knoten die elementare Abschätzung $\operatorname{Stufe}(G)\le 4\log_2 n+2$.

## 2. Untere Schranke aus kurzen Trägern

### 2.1 Ein festgefahrener Zustand

Wähle eine injektive Realisierung der Stufe mindestens $k$. Führe beliebige zulässige Vereinigungen mit Schrittgrösse kleiner als $k$ aus, einschliesslich des linearen Abschlusses, bis keine solche Vereinigung mehr möglich ist. Jede Vereinigung verringert die Rahmenzahl und man kann jede bereits konkret verschwindende Gruppe auf der aktuellen Realisierung betrachten. Es bleiben mindestens zwei Rahmen. Wir brauchen keine Eindeutigkeit des Endzustands.

Für einen gerichteten Weg $P$ sei $D(P)$ der Vektor mit einer Komponente je verbleibendem Rahmen $F$. Sein Eintrag ist die Summe der tatsächlichen orientierten Kantendifferenzen entlang $P$ auf den Kanten von $F$. Setze $\sigma(P)=|\operatorname{supp} D(P)|$. Die Summe der Einträge ist die Differenz der Endpunktwerte. Ein Schritt ändert höchstens einen Eintrag. Auslöschungen sind zugelassen.

Für jeden einfachen Kreis $C$ gilt

$$ D(C)=0\quad\text{oder}\quad \sigma(C)\ge k.\tag{1} $$

Andernfalls summieren sich zwischen zwei und $k-1$ nichtverschwindende Rahmenterme zu null. Eine minimale Nullsumme darunter wäre eine noch mögliche Vereinigung. Dies benutzt nur den lokalen Schritt des Kalküls.

### 2.2 Eindeutigkeit trotz Auslöschungen

**Lemma.** Seien $P,Q$ einfache Wege mit demselben Anfang $a$ und Ende $b$. Auf jedem Anfangsstück beider Wege, den ganzen Weg eingeschlossen, sei $\sigma\le r$. Dann gilt $D(P)=D(Q)$.

**Beweis.** Besuche die gemeinsamen Knoten in der Reihenfolge von $Q$. Induktiv stimmen die Vektoren der beiden Anfangsstücke bis zum zuletzt besuchten gemeinsamen Knoten $u$ überein. Für $u=a$ ist das klar. Sei $v$ der nächste gemeinsame Knoten. Das Stück $Q[u,v]$ hat keinen inneren Knoten auf $P$. Zusammen mit dem Stück auf $P$ zwischen $u,v$ ergibt es einen einfachen Kreis, ausser wenn beide dieselbe Kante nutzen. Im letzten Fall folgt die Behauptung unmittelbar.

Orientiere beide Stücke von $u$ nach $v$, auch wenn dies auf $P$ rückwärts geht. Durch die Induktionsannahme ist der Kreisvektor bis aufs Vorzeichen genau

$$D(Q[a,v])-D(P[a,v]).$$

Sein Träger hat höchstens $2r<k$ Elemente. Nach (1) ist er null. Das beweist den Induktionsschritt und am Ende die Behauptung. Insbesondere müssen die gemeinsamen Knoten auf $P$ und $Q$ nicht dieselbe Reihenfolge haben. $\square$

Die Bedingung an alle Anfangsstücke verhindert, dass man (1) unzulässig auf einen zusammengesetzten geschlossenen Weg anwendet.

### 2.3 Höchstens eine Hyperkante pro Knotenpaar

Betrachte alle einfachen Wege $P$ mit $\sigma(P)=r$, für die jedes echte zusammenhängende Teilstück Trägergrösse kleiner als $r$ hat. Nimm ihre Träger als Hyperkanten auf der Menge der Rahmen. Solche Wege erfüllen die Voraussetzung des Lemmas in **beiden** Orientierungen. Zu einem ungeordneten Endpunktpaar gehört daher höchstens eine Hyperkante. Für $n=|V(G)|$ hat dieser Hypergraph höchstens $\binom n2$ verschiedene Kanten.

Wir zeigen, dass jede Rot-Blau-Färbung der Rahmen eine monochromatische Hyperkante erzeugt. Bei einer nichtkonstanten Färbung erbt jede Graphenkante die Farbe ihres Rahmens. Es gibt verschiedene Knoten $a,b$, die sowohl durch einen roten als auch durch einen blauen Weg verbunden sind. Andernfalls wäre die Zuordnung jedes Knotens zum Paar seiner roten und blauen Zusammenhangskomponenten injektiv. Sie wäre eine Turmeinbettung, die wegen des Vorkommens beider Farben nichttrivial wäre. Isolierte Knoten zählen als eigene Komponenten.

Wähle zwei solche einfachen Wege. Ihre Vektoren sind ungleich, denn ihre Träger sind disjunkt und die Summe der Einträge ist jeweils $x_b-x_a\ne0$. Nach dem Lemma hat mindestens einer ein Anfangsstück mit Trägergrösse grösser als $r$. Wähle auf diesem einfarbigen Weg ein kürzestes zusammenhängendes Teilstück mit Trägergrösse mindestens $r$. Da sich beim letzten Schritt höchstens eine Komponente ändert, ist die Grösse genau $r$. Alle echten Teilstücke haben kleinere Träger. Dies liefert die gesuchte monochromatische Hyperkante.

Da mindestens zwei Rahmen vorhanden sind, existiert eine nichtkonstante Färbung. Der Hypergraph ist also nicht leer, womit auch konstante Färbungen erledigt sind. Folglich $m(r,2)\le\binom n2$.

Bei unabhängiger fairer Färbung ist jede einzelne Hyperkante mit Wahrscheinlichkeit $2^{1-r}$ monochromatisch. Die Vereinigungsabschätzung liefert $\binom n2\,2^{1-r}\ge1$, also $n(n-1)\ge2^r$. Insbesondere $n>2^{r/2}\ge2^{(k-2)/4}$.

**Literaturkorollar.** Der Satz von Radhakrishnan und Srinivasan in der Form bei [Cherkashin und Kozik, A note on random greedy coloring of uniform hypergraphs](https://arxiv.org/abs/1310.1368) liefert $m(r,2)=\Omega(2^r\sqrt{r/\log r})$. Daher sogar

$$ f(k)=\Omega\!\left(2^{k/4}(k/\log k)^{1/4}\right). $$

Die exponentielle Aussage selbst braucht diesen externen Satz nicht.

## 3. Obere Schranke mit drei Armen

Die Idee verallgemeinert das Beispiel T3 aus §12.7 der Ausgangsnotiz. Setze $a=\lfloor k/2\rfloor$, $b=\lceil k/2\rceil$ und $d_1=a,d_2=d_3=b$. Ein Arm der Länge $d_i$ besteht aus einem Würfel $Q_{d_i-1}$ mit Anfang $s$ und gegenüberliegendem Knoten $z_i$, gefolgt von einer einzelnen Kante $z_i t$. Verklebe nur die drei Anfänge $s$ und die drei Enden $t$. Bei Dimension null ist $z_i=s$. Die Knotenzahl ist $\sum_i2^{d_i-1}-1$.

### 3.1 S-Primheit

In einer Turmeinbettung färbe nach der geänderten Koordinate. Gegenüberliegende Kanten eines Quadrats haben dieselbe Farbe. Denn in einem zweifarbigen Quadrat muss jede Farbe zweimal auftreten und zwei gleiche aufeinanderfolgende Farben würden den Ausgangsknoten wiederholen. Somit hat jede Würfelrichtung eine feste Farbe.

Mindestens zwei der drei Schlusskanten haben dieselbe Farbe, etwa Blau. In jedem dieser beiden Würfel gehe von $s$ aus genau die roten Richtungen. Der erreichte Knoten ist von $s$ rein rot und von $t$ rein blau erreichbar. Die beiden erreichten Knoten stimmen deshalb in beiden Koordinaten überein und müssen identisch sein. Da die Würfel nur $s$ gemeinsam haben, sind beide Arme vollständig blau. Insbesondere sind $s,t$ blau verbunden.

Ist die dritte Schlusskante ebenfalls blau, gilt dasselbe Argument. Ist sie rot, gehe im dritten Würfel zuerst alle blauen Richtungen. Der erreichte Knoten ist von $s$ blau und von $t$ rot erreichbar. Wegen der blauen Verbindung von $s,t$ muss er gleich $t$ sein. Aber $t$ gehört zu keinem Würfel. Dies schliesst den Fall aus.

### 3.2 Obere Stufenschranke

Die Quadratflächen erzeugen die internen Kreisräume der Würfel, da man in einem geschlossenen Richtungswort verschiedene Nachbarschritte modulo Quadratgrenzen vertauschen und gleiche Nachbarschritte löschen kann. Wähle je Arm einen kürzesten Weg $P_i$ von $s$ nach $t$. Die Kreise $P_1-P_2$ und $P_1-P_3$ haben Länge $a+b=k$. Sie ergänzen die internen Kreisräume zum ganzen Kreisraum. Tatsächlich ist dessen zusätzliche Dimension zwei nach der Formel $|E|-|V|+1$, und die Schlusskanten von Arm 2 und 3 zeigen die Unabhängigkeit. Bei $k=3$ gibt es keine Quadratflächen.

Somit gibt es eine Kreisbasis mit Längen höchstens $k$. Falls alle Rahmen auf allen Basiskreisen separat Summe null hätten, gäben die Differenzen eines einzelnen Rahmens und seines Komplements zwei Potentiale, deren Summe die Ausgangsplatzierung bis auf Translation ist. Ihr Paar wäre bei mehreren Rahmen eine nichttriviale injektive Turmeinbettung. Es gibt daher stets bis zum Abschluss eine Vereinigung der Grösse höchstens $k$.

### 3.3 Realisierung, die Stufe k erzwingt

Für die $D=\sum_i(d_i-1)$ Würfelrichtungen verwende als positive Inkremente $U_{ij}$ die verschiedenen Potenzen $1,B,\ldots,B^{D-1}$, wobei $B=2|E|+1$. Setze $x_s=0$, $x_t=H=B^D$, innerhalb der Würfel verwende die Teilmengensummen. Die Schlusskanten haben Inkremente

$$ L_i=H-\sum_j U_{ij}. $$

Die Platzierung ist injektiv nach Eindeutigkeit der Basisdarstellung und Disjunktheit der Richtungen. Für $S$ nimmt man alle Primteiler der Inkremente. Jede Würfelrichtung und jede einzelne Schlusskante erhält eine eigene Farbe.

Für jede verschwindende orientierte Kantenteilmenge eines einfachen Kreises schreibe die Gleichung als

$$ \sum_{i,j} c_{ij}U_{ij}+\sum_i e_i L_i=0. $$

Nach Einsetzen der $L_i$ sind die Koeffizienten der Potenzen $c_{ij}-e_i$ und $\sum_i e_i$. Sie haben Betrag kleiner als $B$. Wiederholte Reduktion modulo $B$ und Division liefert

$$ c_{ij}=e_i,\qquad \sum_i e_i=0. $$

Eine Relation mit einem nichtverschwindenden Farbkoeffizienten braucht also alle Farben von mindestens zwei Armen, zusammen mindestens $a+b=k$. Fehlen so viele Farben, dass weniger als $k$ beteiligt sind, verschwindet die Summe farbweise.

Für den linearen Abschluss ersetze $H,U_{ij}$ durch unabhängige formale Variablen und behalte die Formeln für $L_i$ bei. Die Farbgeraden sind paarweise verschieden. Höchstens ein Arm hat Länge eins. Alle Kreisgleichungen gelten identisch wegen der formalen Knotenpotentiale. Induktiv bleiben bei Schritten unter $k$ alle Rahmen einfarbig. Denn eine minimale verschwindende Gruppe aus weniger als $k$ einfarbigen Rahmen verschwindet farbweise und enthält somit nur eine Farbe. Die Verhältnisse innerhalb einer Farbe gelten formal. Der lineare Abschluss kann keine neue Farbe an einen solchen Rahmen binden, weil jede Linearkombination aus ihm auf derselben formalen Geraden liegt. Gemeinsame Normierung ändert keine Verhältnisse. Damit ist Stufe $k$ erreicht.

## 4. Vergleich und Kontrollen

| k | Zwei Würfel | Drei Arme | Beste hier verfügbare obere Schranke |
|---|---:|---:|---:|
| 3 | 4 | 4 | 3 (Dreieck) |
| 4 | 6 | 5 | 5 |
| 5 | 10 | 9 | 7 (A₄ aus Experiment 009) |
| 6 | 14 | 11 | 11 |
| 7 | 22 | 19 | 19 |
| 8 | 30 | 23 | 23 |
| 9 | 46 | 39 | 39 |
| 10 | 62 | 47 | 47 |
| 11 | 94 | 79 | 79 |
| 12 | 126 | 95 | 95 |

Mit Python ab 3.10 prüft `python3 check_growth.py` Grösse, Injektivität, gerichtete Differenzen und Rang der Kreiserzeuger modulo zwei bis $k=20$. Für $3\le k\le11$ testet es zusätzlich sämtliche Zweifärbungen der Richtungen und Schlusskanten bis auf Farbtausch. Es prüft die Kollision von Komponentenpaaren bei nichtkonstanten Färbungen und die Unvermeidlichkeit monochromatischer Träger. Dafür verwendet es die Träger aller anfangsbeschränkten Wege mit Endträgergrösse $r$, also eine mögliche Obermenge der minimalen Träger aus §2.3. Es verwirft bei der Wegsuche keine abweichenden Vektoren stillschweigend, sondern testet auf Widerspruch. Die Tests untersuchen die konstruierten Beispiele, nicht alle Graphen.

Offen bleiben die scharfe Exponentialrate, die Minimalität der kleinen Beispiele und eine unabhängige Begutachtung. Die Argumente beschränken die Stufe des angegebenen Kalküls. Sie behaupten keine entsprechende untere Schranke für beliebige Algorithmen zur Lösung von S-Einheitengleichungen.
