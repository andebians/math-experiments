# Differenzen geschachtelter Mengen und die genaue Grösse der Armkonstruktion

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Eine Familie $\mathcal F\subseteq 2^{[D]}$ heisse hier vollständig, falls für jede Menge $J\subseteq[D]$ zwei Mengen $P,Q\in\mathcal F$ mit $P\subseteq Q$ und $Q\setminus P=J$ existieren. Sei $L(D)$ die kleinste Grösse einer solchen Familie. Die Bedingung $P\subseteq Q$ ist wesentlich.

**Satz.** Für alle hinreichend grossen $D$ gilt

$$L(D)=2^{\lfloor D/2\rfloor}+2^{\lceil D/2\rceil}-1.$$

Bis auf Umbenennung und Komplementbildung gibt es dann zwei Formen. Die erste ist

$$\mathcal C(A,B)=2^A\ \cup\ \{A\cup Z:Z\subseteq B\},\qquad [D]=A\sqcup B,\quad ||A|-|B||\le1.$$

Die zweite ist $(\mathcal C(A,B)\setminus\{A\})\cup\{B\}$. Hier ist jeweils die Menge selbst als Familienmitglied gemeint.

Die Stabilitätsidee für ungerades $D$ folgt dem Beweis von Ellis und Sudakov, [Generating all subsets of a finite set with disjoint unions](https://arxiv.org/abs/1010.4877), insbesondere dem Beweis von Theorem 4. Dort geht es um eine Familie für disjunkte Vereinigungen. Hier gibt es zwei durch Komplementbildung gekoppelte Rollen. Die Reduktion auf zwei fast vollständige Familien und der letzte Reparaturschritt werden deshalb separat bewiesen. Die Priorität dieser speziellen Differenzaussage ist ungeklärt.

## 1. Anwendung auf Graphen

Betrachte einen Arm mit $D$ aktiven Koordinaten wie in [der Armnotiz, §3](009_arms.md). Normiere die aktiven Koordinaten seines Vektorpotentials einzeln auf 0 am Anfang und 1 am Ende. Ersetze jeden aktiven Eintrag durch 1, wenn er genau 1 ist, sonst durch 0. Aus jedem Knoten entsteht so eine Teilmenge von $[D]$.

Für jede nichtleere Wahl $J$ identifiziere wie dort die beiden Projektionswerte auf $J$ an den Enden. Eine dadurch erzeugte Kollision besteht aus einem Knoten mit lauter Nullen auf $J$ und einem mit lauter Einsen auf $J$, die ausserhalb von $J$ übereinstimmen. Andernfalls könnte der übrige Graph in die gemeinsame Gitterlinie gesetzt werden. Die beiden binären Bilder sind geschachtelt und ihre Differenz ist genau $J$. Damit hat dieser Arm mindestens $L(D)$ Knoten. Die blosse Kenntnis einer Differenz bis auf Skalierung würde für diesen Schritt nicht reichen.

- Hat einer der getrennten Arme nur eine aktive Koordinate, so hat jeder andere nach Zusammenfassen gleicher Endvektoren mindestens $k-1$. Mit der Armnotiz folgt für **alle hinreichend grossen Stufen** die exakte Minimalität von $W_k$ unter den dort beschriebenen getrennten Armen, nun einschliesslich der Ausnahme mit einer aktiven Koordinate. Hier ist $L(D)$ monoton, da Projektion auf weniger Koordinaten Vollständigkeit erhält.
- Hat das Kreisbild Rang eins und enthält ein Rahmen nur eine Kante $e$, so ist jeder Kreis in $G-e$ flach. Denn die Koordinate dieses Rahmens ist auf einem Erzeuger des Kreisbilds von null verschieden. Die Kante ist keine Brücke. Nimm $e$ und $G-e$ als Arme. Der zweite hat mindestens $k-1$ aktive Koordinaten. Der Graph $W_k$ hat einen solchen Einzelrahmen an der Zusatzkante. Auch für diese Klasse ist die minimale Knotenzahl somit für alle hinreichend grossen $k$ exakt bestimmt.

Die Aussage liefert keinen expliziten Beginn von „hinreichend gross“. [check_boolean.py](check_boolean.py) behandelt die Grössenformel separat für $2\le D\le6$. Für allgemeine Graphen ohne diese Voraussetzungen bleibt die Lücke bestehen.

## 2. Reduktion auf disjunkte Vereinigungen

Die Familie $\mathcal C$ erzeugt $J$ durch $P=A\setminus J$ und $Q=A\cup(J\cap B)$. Es genügt daher, vollständige Familien mit höchstens der behaupteten Grösse zu betrachten. Wir argumentieren auf einer beliebigen Folge mit $D\to\infty$. Schreibe $m=2^{\lfloor D/2\rfloor}$.

Zerlege $\mathcal F$ in die Familie $X$ der Mengen von Grösse höchstens $D/2$ und die **Komplemente** $Y$ der grösseren Mengen. Es gilt $|X|+|Y|=|\mathcal F|$. Für $P\subseteq Q$ entspricht das Komplement der Differenz der disjunkten Vereinigung $P\sqcup Q^c$.

Fast alle $2^D$ Mengen sind als $X$-Menge disjunkt vereinigt mit einer $Y$-Menge darstellbar. In der Tat liegen bis auf $o(2^D)$ Ausnahmen ihre Grössen im Intervall $D/2\pm D^{2/3}$, etwa nach Tschebyscheff. In einer Darstellung mit falscher Rollenzuordnung hat ein Summand Grösse mindestens $D/2$, der andere höchstens $D^{2/3}$. Dafür gibt es höchstens $2|\mathcal F|\sum_{j\le D^{2/3}}\binom Dj=2^{D/2+o(D)}$ mögliche Vereinigungen.

Wir zählen alle disjunkten Kreuzpaare zwischen $X$ und $Y$, auch wenn sie dieselbe Vereinigung ergeben. Ihre Anzahl $e$ ist mindestens $(1-o(1))2^D$.

## 3. Stabilität bei geradem D

Wir halten eine Hilfsaussage fest. Auf $2l$ Elementen seien $|X|,|Y|=(1+o(1))2^l$, und disjunkte Kreuzpaare überdecken fast alle Teilmengen. Dann liegen $X,Y$ bis auf jeweils $o(2^l)$ Änderungen auf den Potenzmengen zweier komplementärer $l$-Mengen.

Für jedes Element seien $p,q$ seine Anteile in $X,Y$. Es gilt $pq=o(1)$, da fast alle Paare disjunkt sind. Ferner ist $p+q\ge1/2-o(1)$, weil fast die Hälfte aller zu überdeckenden Mengen das Element enthält. Beide Fehler sind gleichmässig in der Elementwahl. Weise jedes Element der Seite mit dem höheren Anteil zu. Dieser Anteil ist mindestens $1/2-o(1)$. Jede Menge mit einem Element der falschen Seite verfehlt mindestens den Anteil $1/2-o(1)$ der möglichen Partner. Daher gibt es auf jeder Seite nur $o(2^l)$ solche Mengen. Beide zugewiesenen Grundmengen haben mindestens $l$ Elemente, also genau $l$. Das beweist die Hilfsaussage.

Für gerades $D$ folgen die benötigten Grössen aus $|X|+|Y|\le2m$ und $|X||Y|\ge(1-o(1))m^2$.

## 4. Stabilität bei ungeradem D

Nun $D=2l+1$. Setze $|X|=\alpha m$, $|Y|=\beta m$. Dann

$$\alpha+\beta\le3,\qquad 2-o(1)\le\alpha\beta\le9/4,\qquad 1-o(1)\le\alpha,\beta\le2+o(1).$$

**Zuweisung.** Jedes Element hat für grosse $D$ auf genau einer Seite Anteil mindestens $1/3$. Falls dies für eine Folge von Elementen fehlschlägt, gilt auf einer Teilfolge entweder $p,q<1/3$ oder $p,q\ge1/3$. Im ersten Fall müssen die Vereinigungen mit dem Element die Ungleichung $1-o(1)\le\alpha\beta(p+q-2pq)$ erfüllen. Der Klammerausdruck ist dort höchstens $4/9$, mit Gleichheit im Abschluss nur bei $p=q=1/3$. Im zweiten Fall gilt $2-o(1)\le\alpha\beta(1-pq)$. Beide Fälle erzwingen $p,q=1/3+o(1)$ und $\alpha,\beta=3/2+o(1)$.

Nach Entfernen aller Mengen mit diesem Element haben beide Familien Grösse $(1+o(1))m$ und überdecken fast alle Mengen des verbleibenden $2l$-Universums. §3 macht sie bis auf $o(m)$ Änderungen zu zwei komplementären Potenzmengen. Die beiden Teilfamilien mit dem Element haben je $(1/2+o(1))m$ Mitglieder. Fast alle ihre Kreuzpaare mit der jeweils gegenüberliegenden Teilfamilie ohne das Element müssen disjunkt sein, weil die Summe der beiden Paarzahlen nur $(1+o(1))m^2$ beträgt und $(1-o(1))m^2$ verschiedene Vereinigungen benötigt werden. Damit liegen nach Streichen des Elements auch diese Teilfamilien bis auf $o(m)$ Ausnahmen in ihren jeweiligen Potenzmengen. Denn ein fremdes Element kostet mindestens $(1/2-o(1))m$ Partner. Nun werden mindestens $(1/4-o(1))m^2$ Vereinigungen doppelt gezählt. Wähle auf beiden Seiten unabhängig eine Menge, die sowohl mit als auch ohne das Element vorhanden ist, und füge das Element wahlweise links oder rechts hinzu. Das ist ein Widerspruch.

**Grössen der Teile.** Die Zuweisung liefert eine Partition $A,B$. Eine Menge in $X$ mit einem Element aus $B$ hat höchstens $2|Y|/3$ Partner. Da $e/(|X||Y|)\ge8/9-o(1)$, liegen mindestens $2/3-o(1)$ der Mengen von $X$ in $2^A$, analog für $Y$. Somit haben beide Teile mindestens $l$ Elemente. Vertausche bei Bedarf die Rollen, so dass $|A|=l,|B|=l+1$. Ein Rollentausch entspricht für die spätere Rückübersetzung der Komplementbildung, da $D$ ungerade ist.

**Austausch.** Setze $x=|X\cap 2^A|/m$. Dann $1\ge x\ge2\alpha/3-o(1)$. Ersetze alle Mengen von $Y$ ausserhalb $2^B$ durch fehlende Mengen von $2^B$, soweit möglich. Höchstens $o(m)$ überschiessende Mengen werden verworfen. Jede entfernte Menge hatte höchstens $2\alpha m/3$ Partner, jede neue mindestens $xm$. Die neue Paarzahl ist also mindestens $e-o(m^2)$. Eine Menge aus $X$ ausserhalb $2^A$ hat danach höchstens $m$ Partner. Folglich

$$ 2-o(1)\le x\beta+(\alpha-x)=\alpha+x(\beta-1)\le2+o(1). $$

Wegen $\alpha\le3/2+o(1)$ und $\alpha\beta\ge2-o(1)$ bleibt $\beta-1$ positiv von null getrennt. Also $x=1-o(1)$ und $\alpha+\beta=3-o(1)$.

Tatsächlich wurden nur $o(m)$ Mengen von $Y$ ausgetauscht. Andernfalls hätte auf einer Teilfolge der Austausch einen positiven Anteil von $m^2$ gewonnen, es sei denn $\alpha\to3/2$. Im Ausnahmefall gilt auch $\beta\to3/2$. Die $(1/2+o(1))m$ unreinen Mengen von $X$ verbrauchen bereits mindestens $(1/4-o(1))m^2$ fehlende Paare. Mehr als $(1/4+o(1))m^2$ fehlen insgesamt nicht. Jede unreine Menge von $Y$ verfehlt aber zusätzlich mindestens $(1/2-o(1))m$ reine Mengen von $X$. Auch das ist unmöglich.

Schliesslich gibt es nur $o(m)$ fehlende Mengen von $2^B$ in $Y$. Für jede fehlende Menge $V$ sind $m$ Ziele $U\sqcup V$ mit $U\subseteq A$ zu erzeugen. Mit reinen Partnern aus $Y$ muss die $X$-Menge unrein sein und legt $U$ fest. Das deckt höchstens $(1/2+o(1))m$ Ziele je $V$. Unreine Partner aus $Y$ liefern insgesamt $o(m^2)$ Paare. Da fast alle Ziele erreicht werden, folgt die Behauptung. Damit sind beide Familien bis auf $o(m)$ Änderungen die behaupteten Potenzmengen.

## 5. Exakte Reparatur

Nach Rückübersetzung gilt $|\mathcal F\triangle\mathcal C(A,B)|=o(m)$. Es sei $s$ die Anzahl fehlender echter Teilmengen von $A$, $t$ die Zahl der echten Teilmengen $V\subsetneq B$ mit $V^c\notin\mathcal F$, und $z$ die Anzahl zusätzlicher Mengen ausserhalb von $\mathcal C$. Wegen des gemeinsamen Mittelpunkts $A$ ist $z\le s+t+1$. Jede zusätzliche Menge enthält ein Element von $B$ und lässt ein Element von $A$ aus.

Betrachte die Ziele $U\sqcup V$ mit $U\subsetneq A,V\subsetneq B$, die als $P\sqcup Q^c$ für $P\subseteq Q$ aus $\mathcal F$ darzustellen sind. Für eine fehlende Zeile $U$ muss mindestens eine Zusatzmenge auftreten. Hat diese die Rolle $P$ und ist $Q$ kanonisch, so gilt $P\cap A=U$. Wähle für jede solche Zusatzmenge ein Element aus $P\cap B$. Jede Menge $V$, die alle gewählten Elemente vermeidet, ist über diese Darstellungen unerreichbar. Gibt es $j_U$ Zusatzmengen mit diesem $A$-Anteil, bleiben mindestens $2^{|B|-j_U}-1$ echte $V$ übrig. Ist nur $Q$ zusätzlich, legt es $V$ fest, da ein kanonisches $P$ für dieses Ziel in $A$ liegen muss. Das rettet höchstens $z$ weitere Ziele je Zeile. Zwei Zusatzmengen liefern insgesamt höchstens $z^2$ Paare.

Falls $s+t>0$ auf einer unendlichen Folge, wechsle durch Komplementieren und Vertauschen bei Bedarf zu $s\ge t$. Dann $s\ge1$, $z\le3s$ und $\sum j_U\le z$. Mindestens die Hälfte der fehlenden Zeilen hat $j_U\le6$. Sie lassen insgesamt mindestens $(s/2)(m/64-1-z)$ Ziele für Paare aus zwei Zusatzmengen übrig. Dies übersteigt $z^2$ für grosse $D$, weil $s=o(m)$ und $z\le3s$. Folglich fehlen keine echten Zeilen oder Spalten.

Ist nur noch $A$ selbst abwesend, so gibt es höchstens eine Zusatzmenge. Ohne $A$ erfordert die Differenz $A$ ein Paar $P,P\cup A$ mit nichtleerem $P\subseteq B$. Hier ist $P$ eine Zusatzmenge. Die Differenz $B$ erfordert zugleich ein Paar $Q,Q\cup B$ mit $Q\subsetneq A$. Die einzige mögliche gemeinsame Zusatzmenge ist $B$ selbst. Umgekehrt genügt dieser Ersatz. Jede Differenz, die beide Teile trifft, hat in §2 eine Darstellung ohne den Mittelpunkt. Echte Teilmengen von $A$ werden ausgehend von $\varnothing$ erzeugt, echte Teilmengen von $B$ durch eine Differenz mit oberem Ende $[D]$. Die Differenzen $A$ und $B$ liefert die neue Menge $B$ zusammen mit $[D]$ beziehungsweise $\varnothing$. Damit ist die zweite Form vollständig. Beide Formen haben exakt die behauptete Grösse. $\square$

## 6. Kleine Dimensionen

Das Programm [check_boolean.py](check_boolean.py) beginnt mit der leeren und vollen Menge. Die Differenz $[D]\setminus\{i\}$ verlangt entweder den Singleton $\{i\}$ als unteres oder sein Komplement als oberes Ende. Wähle für jedes $i$ einen solchen Zeugen. Bis auf Permutationen und globales Komplement reicht die Anzahl der gewählten Singletons von null bis $\lfloor D/2\rfloor$. Danach wird für eine noch fehlende Differenz über sämtliche möglichen Endpunktpaare verzweigt. Der Test kontrolliert beide Konstruktionen und schliesst kleinere Familien für $D=2,3,4,5,6$ aus. Er beansprucht keine Klassifikation der kleinen Extremalfamilien.

Status: Beweisentwurf. Die genaue Klassifikation betrifft Mengenfamilien. Eine Klassifikation der Graphen folgt daraus nicht, weil die binäre Abbildung Information verlieren kann.
