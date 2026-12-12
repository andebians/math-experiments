# Eine einzige Graphenfamilie erfasst S-Einheitengleichungen jeder Länge

Experiment 009 · 12. Dezember 2026 · Beweisentwurf über den rationalen Zahlen

## 1. Ergebnis und Reichweite

Sei $k\ge3$, $S$ eine endliche Primzahlmenge mit $2\in S$. Schreibe $U_S$ für die rationalen S-Einheiten einschliesslich beider Vorzeichen. Betrachte zwei endliche Listen.

* $L_k(S)$ enthält die geordneten nichtdegenerierten Lösungen von $u_1+\dots+u_k=0$ in $U_S$, bis auf gemeinsame Skalierung. Keine echte nichtleere Teilsumme darf verschwinden.
* $R_k(S)$ enthält die injektiven Realisierungen des [Graphen W_k](009_arms.md) mit Kantendifferenzen in $U_S$, normiert durch Translation und Skalierung an einer festen gerichteten Kante. Nichtkanten unterliegen keiner Differenzbedingung. Die beiden Würfel der Dimensionen $\lfloor k/2\rfloor,\lfloor(k-1)/2\rfloor$ teilen den Ursprung. Die beiden fernen Ecken sind durch eine Kante verbunden.

**Satz.** Aus jeder der zwei Listen lässt sich die jeweils andere berechnen. Jede reicht auch für alle kürzeren Gleichungen ab Länge zwei. Ein einziger Graph auf $N(k)=2^{\lfloor k/2\rfloor}+2^{\lfloor(k-1)/2\rfloor}-1$ Knoten genügt. Das Argument für die Rückrichtung von der Graphenliste zu den Gleichungen benötigt keine Information über den Rahmenkalkül.

Für $h(a/b)=\log\max(|a|,|b|)$ in gekürzter Darstellung bezeichne $B_j$ das Maximum von $h(u_i/u_l)$ über alle Paare und Lösungen der Länge $j$, $H_k$ entsprechend das Maximum über Quotienten zweier Kantendifferenzen in $R_k(S)$. Leere Maxima seien null. Mit $M=|E(W_k)|$ gilt

$$ H_k\le (M-1)(B_k+\log 2),\qquad
\max_{2\le j\le k} B_j\le 3^{k-3}(H_k+2\log 2)-\log 2. $$

Bei Normierung einer Kante auf 1 liegt $H_k$ zwischen der maximalen normierten Kantenhöhe und ihrem Doppelten. Aus einer Höhenobergrenze folgt eine Liste durch endliche Suche über gekürzte Brüche, aus einer Liste folgt die Höhe durch Maximum.

Ohne $2\in S$ erhält man alle Gleichungen über $S$ aus $R_k(S\cup\{2\})$ durch Filtern der normierten Lösungen. Eine Äquivalenz bei unverändertem ungeradem Primzahlsatz wird nicht behauptet.

## 2. Kürzere Gleichungen aus genau k Termen

Wähle in einer nichtdegenerierten Nullsumme der Länge $j<k$ einen Term $u$ mit kleinstem Zweierexponenten $v_2$. Setze $d=k-j$ und ersetze ihn durch

$$ u/2,\ u/2^2,\ \ldots,\ u/2^d,\ u/2^d. $$

Die neuen Terme summieren sich zu $u$. Jede nichtleere echte Auswahl aus ihnen hat Summe $mu/2^d$ mit $0<m<2^d$, also Zweierexponenten strikt unter $v_2(u)$. Kein Teil der alten übrigen Terme kann diese Summe aufheben. Die neue Lösung ist nichtdegeneriert. Vollständige Enumeration gelingt durch Zusammenfassen aller möglichen Gruppen und Filtern. Für die Höhe kann man $u$ als das Doppelte des ersten neuen Terms lesen. Daher $B_j\le B_k+\log 2$.

## 3. Von den Gleichungen zum Graphen

Benutze alle Quadratflächen beider Würfel und einen Kreis aus zwei maximalen Ketten und der Zusatzkante. Sie erzeugen den Kreisraum über den rationalen Zahlen, da die Quadrate innerhalb der Würfel genügen und nur ein weiterer unabhängiger Kreis hinzukommt. Für $k=3$ gibt es nur das Dreieck. Alle Längen sind höchstens $k$.

Zerlege jede gerichtete Kreissumme in minimale Nullsummen. Verbinde zwei Kanten, wenn sie im gleichen Block vorkommen. Wären die Kanten so in mehrere Komponenten getrennt, verschwände auf jedem Erzeugerkreis die Summe jeder Komponente separat. Integration einer Komponente und ihres Komplements ergäbe zwei nichtkonstante Potentiale mit injektiver Summe. Dies widerspricht der [S-Primheit von W_k](009_arms.md). Über höchstens $M-1$ Quotienten aus den Blöcken erhält man jeden Kantenquotienten. Mit §2 folgt die erste Höhenschranke.

## 4. Von einem Graphen zu allen Gleichungen

Induktion über $j\le k$, beginnend mit $B_2=0$. Betrachte eine nichtdegenerierte Nullsumme von $j\ge3$ Termen.

**Fall A. Keine echte vorzeichenbehaftete Relation.** Es gebe keine Relation $\sum_i \epsilon_i u_i=0$ mit $\epsilon_i\in\{-1,0,1\}$ und nichtleerem echtem Träger. Wähle wieder $u$ minimaler Zweierbewertung. Die übrigen $j-1$ Terme haben paarweise verschiedene Teilmengensummen, sonst ergäbe Subtraktion eine verbotene Relation.

Füge als weitere Richtungen $u/2,\dots,u/2^d$ hinzu, mit $d=k-j$. Die $k-1$ Richtungen haben weiterhin verschiedene Teilmengensummen. Jede nichttriviale vorzeichenbehaftete Summe der hinzugefügten Richtungen ist $mu/2^d$ mit $0<|m|<2^d$, da jede Zweierpotenz grösser als die Summe aller kleineren ist. Sie kann keine Kombination der alten Richtungen mit ganzzahligen Koeffizienten aufheben.

Teile die Richtungen nach den Würfeldimensionen auf. Platziere den ersten Würfel durch Teilmengensummen, den zweiten durch **negative** Teilmengensummen. Die Platzierung ist in jedem Würfel injektiv. Eine Überschneidung ausserhalb des Ursprungs wäre eine nichtleere Nullsumme der Richtungen. Die Differenz von der ersten fernen Ecke zur zweiten ist $u/2^d$, bei $d=0$ also $u$. Damit kommen alle ursprünglichen Terme bis auf Vorzeichen als Kantendifferenzen vor, wobei für $d>0$ der Term $u$ durch das Doppelte einer Differenz dargestellt wird. Die Quotientenhöhen sind höchstens $H_k+\log 2$.

**Fall B. Eine echte vorzeichenbehaftete Relation existiert.** Wähle eine solche mit kleinstem Träger und schreibe sie als

$$ \sum_{i\in P}u_i=\sum_{i\in Q}u_i,\qquad R=[j]\setminus(P\cup Q). $$

Alle drei Mengen sind nichtleer, wegen Nichtdegeneriertheit und Echtheit. Die vorzeichenbehaftete Nullsumme auf $P\cup Q$ ist minimal. Sie kontrolliert daher alle Quotienten auf dieser Menge durch $B=\max_{2\le l<j}B_l$. Nun gilt

$$ 2\sum_{i\in P}u_i+\sum_{i\in R}u_i=0. $$

Diese Gleichung hat weniger als $j$ Terme in derselben Einheitengruppe. Sie kann entartet sein. Zerlege sie deshalb in minimale Nullsummen. **Jeder Block trifft P**, denn ein reiner R-Block wäre eine echte verschwindende Teilsumme des Originals. Jeder Term in $R$ ist somit über einen Quotienten der Höhe höchstens $B+\log 2$ an einen Term von $P$ gebunden. Zwei solche Verbindungen und ein Quotient innerhalb von $P\cup Q$ kosten höchstens $3B+2\log 2$.

Bei $j=3$ liefert dies im zweiten Fall sogar $\log 2$, denn $P,Q,R$ sind einelementig. Somit ist $B_3\le H_k+\log 2$. Iteration der Rekursion für das laufende Maximum plus $\log 2$ gibt die zweite Schranke. Damit sind auch diejenigen Lösungen erfasst, deren direkte Würfelplatzierung Kollisionen hätte.

## 5. Verschärfung auf Graphen ohne K₄-Minor

Der ganze Satz gilt auch, wenn anstelle von $W_k$ ausschliesslich die [Eckenkonstruktion](009_corners.md) verwendet wird, mit $M=3(N(k)-1)/2$. In §3 benutzt man ihre dort bewiesene S-Primheit und die rekursive Kreisbasis. In einem Block der Dimension $d$ kommt zu den beiden Basen der Kinder ein Kreis der Länge $2d$ hinzu. Im Gesamtgraphen kommt ein Kreis der Länge $k$ hinzu. Damit sind alle Basislängen höchstens $k$. In §4 schränkt man die Platzierung auf den spannenden Teilgraphen ein. Jede Richtung ist weiterhin an einer Kante ablesbar, denn ein kürzester Weg zwischen den Blockpolen benutzt jede Richtung genau einmal. Die Zusatzkante bleibt erhalten.

Damit genügt für die allgemeine Aufzählungsaufgabe bereits eine explizite Familie [ohne K₄-Minor](009_series.md). Der Beweis benutzt die Konstruktion und hängt nicht von der vorgeschlagenen Minimalität in dieser Klasse ab.

## 6. Was das für die ursprüngliche Frage bedeutet

Für festes $k$ und $2\in S$ genügt die Liste für genau $k$ Terme ohne Koeffizienten. Für variable Primzahlmengen folgt eine uniforme Reduktion auch für rationale Koeffizienten durch Hinzunehmen ihrer Primteiler, Absorbieren in die Variablen und Filtern nach Rückskalierung. Für $\sum a_i x_i=1$ zählt dabei die rechte Seite als zusätzlicher Term. Nach Normierung dieses Terms auf $-1$ ist die Skalierung festgelegt.

Damit ist die effektive Aufzählung für die Familie $W_k$ mit variablem $k,S$ bereits so umfassend wie die allgemeine Aufzählung nichtdegenerierter rationaler S-Einheitengleichungen. Umgekehrt liefert ein allgemeiner Gleichungslöser über die Zerlegung aller einfachen Kreise und das Komponentenargument aus §3 die Realisierungen jedes zusammenhängenden S-primen Graphen mit mindestens einer Kante. Diese Implikationen sind unabhängig von unbewiesenen Effektivitätssätzen. Sie geben weder einen solchen allgemeinen Löser noch eine Laufzeituntergrenze. Die Minimalität von $N(k)$ im Rahmenkalkül würde keine Minimalität unter beliebigen Rechenverfahren beweisen.

[check_bridge.py](check_bridge.py) testet primitive Multimengen aus den vorzeichenbehafteten 2,3-Einheiten mit ganzzahligem Absolutbetrag bis 12 für Längen 3 bis 8. Die Anzahlen in Fall A und B sind der Reihe nach (6,2), (18,26), (0,136), (0,222), (0,198), (0,116). Zusätzliche Beispiele mit Dreierpotenzen testen Fall A bis Länge 9. Siehe auch die [Literatureinordnung](009_prior.md).
