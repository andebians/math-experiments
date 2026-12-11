# Wann ist der Exponent 1/2 notwendig?

Experiment 009 · Zwischenstand vom 11. Dezember 2026

Wir benutzen [die Wachstumsnotiz](009_growth.md), insbesondere deren §2.1. Für die minimale Knotenzahl $f(k)$ bleibt $f(k)=2^{k/2+o(k)}$ eine **Vermutung**. Die folgenden Aussagen betreffen eine einzelne Realisierung in einem Zustand, in dem keine weitere Vereinigung mit weniger als $k$ Rahmentermen möglich ist. Ein solcher Zustand mit mindestens zwei Rahmen existiert für jede Realisierung der Stufe mindestens $k$.

## 1. Von einer Färbung zu zwei Wegen

Seien $n$ die Knotenzahl, $h$ die Anzahl verbleibender Rahmen, $D(P)\in\mathbb Q^h$ der Vektor der gerichteten Rahmensummen und

$$V=\operatorname{span}_{\mathbb Q}\{D(C):C\text{ einfacher Kreis}\},\qquad d=\dim V.$$

Für jedes feste geordnete Endpunktpaar liegen alle Wegvektoren in derselben affinen Verschiebung $A$ von $V$, da die Differenz zweier Wege ein Umlauf ist. Die Voraussetzung liefert $|\operatorname{supp}D(C)|\ge k$ für jeden einfachen Kreis mit $D(C)\ne0$. Sie liefert das nicht automatisch für alle von null verschiedenen Vektoren in $V$.

Jede nichtkonstante Rot-Blau-Färbung der Rahmen liefert zwei verschiedene Knoten mit einem roten und einem blauen Weg dazwischen, wie in §2.3 der Wachstumsnotiz. Wir können zwei intern disjunkte Wege wählen. Nimm zwei auf dem blauen Weg aufeinanderfolgende Schnittpunkte mit dem roten und das entsprechende rote Teilstück. Orientiere beide vom kleineren zum grösseren Knoten in einer festen Ordnung. Die Vektoren $x,y\in A$ haben disjunkte Träger und sind beide ungleich null, weil ihre Komponentensummen dieselbe von null verschiedene Endpunktdifferenz sind. Ihre Differenz ist der Vektor eines einfachen Kreises. Daher haben ihre Träger zusammen mindestens $k$ Elemente. Insbesondere gilt $h\ge k$.

## 2. Wenige Rahmen und Bündel

Bei einer gleichverteilten Färbung mit genau $\lfloor h/2\rfloor$ roten Rahmen wird jede feste Hyperkante der Wachstumsnotiz, $r=\lfloor(k-1)/2\rfloor$, mit derselben Wahrscheinlichkeit einfarbig. Die Vereinigungsabschätzung ergibt

$$
\binom n2\ge\frac{\binom hr}{\binom{\lfloor h/2\rfloor}r+\binom{\lceil h/2\rceil}r}.
$$

Für $h=k+o(k)$ ist die rechte Seite $2^{k-o(k)}$ nach der Binomialabschätzung von Stirling.

**Bündellemma.** Sind die Rahmen in $t\ge2$ nichtleere Bündel zerlegt und trifft der Träger jedes nichtverschwindenden einfachen Kreisvektors jedes Bündel, dann ist $\binom n2\ge 2^{t-1}-1$.

Fixiere ein Bündel als blau und färbe jede nichtleere Auswahl der übrigen Bündel rot, den Rest blau. Wähle ein Endpunktpaar wie in §1. Der rote Wegvektor trifft genau die roten Bündel. Für zwei Färbungen mit demselben Paar liegen beide roten Wege in dem Teilgraphen ohne das fixierte Bündel. Dort hat jeder einfache Kreis Vektor null, also haben die gleich orientierten roten Wege denselben Vektor. Das erzwingt dieselbe Auswahl. Insbesondere kann man für $h=k$ alle Einzelrahmen nehmen und erhält $n>2^{k/2}$ für $k\ge3$.

## 3. Wenige unabhängige Kreisvektoren

**Satz.** Für $d\le k$ gilt

$$
1-2^{1-h}\le \binom n2\, 2^{-(k-d)}\sum_{j=0}^{d}\binom{k-d}j.
$$

Binomialkoeffizienten oberhalb des oberen Index werden als null gelesen. Damit folgt $n\ge 2^{k/2-o(k)}$ für $d=o(k)$, unabhängig von $h$.

**Zähllemma.** In einem affinen Raum von Kandidatenpaaren $(x,y)$ der Dimension höchstens $j$ seien noch Koordinaten unabhängig fair zu färben. Rot fordert $y_i=0$, Blau fordert $x_i=0$. Die Wahrscheinlichkeit, dass ein zulässiges Paar mit mindestens $s$ aktiven verbleibenden Positionen existiert, ist höchstens

$$F(s,j)=2^{-s}\sum_{i=0}^j\binom si.$$

Aktiv heisst, dass mindestens einer der beiden Einträge ungleich null ist. Leere Kandidatenräume sind erfolglos. Für $s=0$ gilt die Behauptung. Für Dimension null müssen mindestens $s$ festliegende Farben getroffen werden. Überspringe identisch inaktive Koordinaten. An einer anderen Position reduziert mindestens eine der zwei Farbentscheidungen die affine Dimension oder macht den Raum leer, weil sie eine nicht identisch verschwindende affine Funktion auf null setzt. Die andere erhöht die Dimension nicht. Unabhängig vom Ausgang sinkt die erforderliche Anzahl aktiver Positionen um höchstens eins. Induktion über die verbleibenden Koordinaten und die Pascal-Identität liefern die Schranke durch $[F(s-1,j-1)+F(s-1,j)]/2$. Sind weniger als $s$ Koordinaten übrig, ist Erfolg unmöglich.

**Beweis des Satzes.** Färbe alle Rahmen unabhängig fair. Für ein festes Knotenpaar beginne in $A\times A$. Wähle $d$ Koordinaten, deren Projektion auf $V$ invertierbar ist. Lege ihre Farben zuerst offen. Die $d$ Nullbedingungen sind unabhängig, weil jede gewählte Koordinate auf genau einer der zwei Kopien festgelegt wird und die Projektion auf beiden Kopien invertierbar ist. Es bleiben Dimension $d$ und mindestens $k-d$ erforderliche aktive Positionen. Wende das Zähllemma an und summiere über alle ungeordneten Knotenpaare mit der festen Orientierung. Die zwei konstanten Färbungen sind die einzigen Ausnahmen, die wir zulassen müssen.

## 4. Viele disjunkte Koordinatenbasen

Auch bei grossem $d$ kann die Zählung greifen. Angenommen, $V$ besitzt $t$ disjunkte Koordinatenbasen, also disjunkte Mengen mit je $d$ Koordinaten, auf die $V$ jeweils bijektiv projiziert. Für eine Folge von Beispielen mit $k\to\infty$ genüge

$$ \log(1+d/k)=o(t). $$

Dann gilt wieder $n\ge 2^{k/2-o(k)}$.

**Beweis.** Der Fall $d=o(k)$ ist bereits erledigt. Auf jeder Teilfolge mit $d/k$ nach unten positiv beschränkt gilt $t\to\infty$. Wähle $q=o(t)$ mit $d2^{-q}=o(k)$, etwa $q=\lceil\sqrt{t(1+\log_2(1+d/k))}\rceil$. Wähle unabhängig von der Färbung $q$ der Basen gleichverteilt ohne Zurücklegen und decke ihre Farben auf.

Die verbleibenden homogenen Richtungsräume in beiden Kopien von $V$ hängen nur von den aufgedeckten Farben ab, nicht von den Endpunkten. Für eine Kopie mit aktueller Dimension $j$ gibt es unter den Koordinaten der nächsten Basis $j$ unabhängige Einschränkungen auf diesen Unterraum. Jede wird mit Wahrscheinlichkeit $1/2$ auf dieser Kopie erzwungen. Die erwartete Dimension danach ist höchstens $j/2$. Die erwartete Gesamtdimension nach $q$ Runden ist höchstens $2d2^{-q}=o(k)$.

Fixiere für jede vollständige nichtkonstante Färbung vor der zufälligen Basenauswahl deterministisch einen Zeugen aus §1 und genau $k$ seiner aktiven Positionen. Jede wird mit Wahrscheinlichkeit höchstens $q/t$ aufgedeckt. Der erwartete Verlust beträgt höchstens $kq/t=o(k)$. Für konstante Färbungen setze den Verlust null. Nach Markov gibt es deterministische Schwellen $j_k,b_k=o(k)$, die Restdimension und Verlust mit Wahrscheinlichkeit $1-o(1)$ gleichzeitig einhalten. Bedinge nur auf die aufgedeckten Daten mit Restdimension höchstens $j_k$, **nicht** auf geringen Verlust. Die übrigen Farben bleiben unabhängig. Das Zähllemma mit $s=k-b_k$ ergibt daher

$$1-o(1)\le\binom n2 F(k-b_k,j_k)=\binom n2\,2^{-k+o(k)}.$$

Das beweist die Behauptung auch auf gemischten Folgen, indem man jede etwaige Gegenbeispielteilfolge nochmals nach dem Verhalten von $d/k$ aufteilt.

## 5. Einordnung und Gegenprüfungen

Bei den Richtungsrahmen der zwei Würfel ist der Rang eins, bei den drei Armen zwei. Die internen Quadratvektoren sind null, die übrigen Basiskreise liefern wegen der getrennten Richtungen unabhängige Vektoren. Diese Rechnungen betreffen die angegebenen Realisierungen.

Ein pauschal kleiner Rang folgt nicht allein aus S-Primheit. Mit $l\ge3$ gleich langen Armen der Länge $a\ge2$ funktioniert der Beweis aus §3 der Wachstumsnotiz unverändert mit $k=2a$. Es genügen die Kreise des ersten Arms gegen die übrigen. Die Schlusskanten liefern Rang $l-1$, und innerhalb jeder der $a$ Positionen kann man je eine Richtung aus den Armen 2 bis $l$ als Koordinatenbasis verwenden. Die Knotenzahl ist $2+l(2^{a-1}-1)$. Das widerlegt keine Vermutung über **minimale** Beispiele.

Separate KI-Gegenprüfungen fanden im Weglemma, in den Würfel- und Armkonstruktionen und im linearen Abschluss der bisherigen Notizen keinen Widerspruch. Die neuen Rangargumente sind Arbeitsbeweise. Eine menschliche oder formale Prüfung steht aus. Insbesondere fehlt ein Beweis, dass extremale Graphen eine der hinreichenden Bedingungen erfüllen. Der allgemeine Exponent bleibt zwischen $1/4$ und $1/2$.
