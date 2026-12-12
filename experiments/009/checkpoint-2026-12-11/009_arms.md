# Ein gemeinsamer Eckpunkt und eine zusätzliche Kante

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Sei $f(k)$ wie in der [Wachstumsnotiz](009_growth.md) die kleinste Knotenzahl eines S-primen Graphen der Stufe genau $k$. Die folgenden Aussagen verbessern die dortige obere Schranke für ungerade Stufen und geben zwei eingeschränkte Optimalitätsresultate. Das allgemeine Problem bleibt offen.

## 1. Eine kleinere Konstruktion

Für $k\ge3$ setze $a=\lfloor k/2\rfloor$, $b=\lfloor(k-1)/2\rfloor$. Verklebe $Q_a$ und $Q_b$ nur im Ursprung $o$. Verbinde die beiden gegenüberliegenden Ecken $u,v$ durch eine zusätzliche Kante. Bezeichne den Graphen mit $W_k$.

$$\boxed{\operatorname{Stufe}(W_k)=k,\qquad f(k)\le 2^a+2^b-1.}$$

| k | Dimensionen | Bisherige drei Arme | W_k |
|---|---|---:|---:|
| 3 | 1, 1 | 4 | 3 |
| 4 | 2, 1 | 5 | 5 |
| 5 | 2, 2 | 9 | 7 |
| 6 | 3, 2 | 11 | 11 |
| 7 | 3, 3 | 19 | 15 |
| 8 | 4, 3 | 23 | 23 |
| 9 | 4, 4 | 39 | 31 |
| 10 | 5, 4 | 47 | 47 |
| 11 | 5, 5 | 79 | 63 |

**S-Primheit.** Jede Turmeinbettung färbt die Kanten nach der geänderten Koordinate. Wie in [der Notiz über zwei Würfel](009_levels.md) haben parallele Würfelkanten dieselbe Farbe. Die Zusatzkante sei rot. Gehe von $o$ in beiden Würfeln jeweils genau die blauen Richtungen. Beide erreichten Knoten sind blau von $o$ erreichbar und rot miteinander verbunden, über $u,v$. Injektivität macht sie gleich. Der einzige gemeinsame Knoten ist $o$, also gibt es keine blaue Richtung.

**Stufe.** Die Quadratflächen erzeugen die beiden internen Kreisräume. Ein Kreis von $o$ über $u,v$ zurück zu $o$, jede Richtung einmal, ergänzt sie zur Erzeugung des gesamten Kreisraums. Er hat Länge $a+b+1=k$. Für $k=3$ gibt es keine Quadratflächen. Die Kreisbasis-Schranke aus §3 der Zweiwürfelnotiz ergibt die obere Schranke.

Für die Gegenrichtung seien $m=|E(W_k)|$, $B=2m+1$. Verwende auf den Würfelrichtungen die verschiedenen Inkremente $1,B,\ldots,B^{k-2}$ und als Werte die Teilmengensummen. Die Differenz auf der Zusatzkante ist die Differenz der beiden vollen Summen. Wähle $S$ als die Primteiler aller Inkremente einschliesslich dieser Differenz. Die Platzierung ist injektiv. Orientiere die Richtungen durch Vorzeichenwechsel so, dass der ergänzende Kreis alle $k$ Farben positiv durchläuft. Die $k$ Inkremente haben dann als einzige formale Relation ihre Summe null.

Für tatsächliche verschwindende Kantenteilmengen eines einfachen Kreises liegen alle Koeffizienten nach Einsetzen der Zusatzkante betragsmässig unter $B$. Reduktion modulo $B$ und wiederholte Division zeigen, dass die Relation auch formal gilt. Fehlt eine Farbe, verschwindet die Summe deshalb farbweise. Der lineare Abschluss respektiert die verschiedenen formalen Farbgeraden genau wie in §4 der [Zweiwürfelnotiz](009_levels.md). Also kann kein Schrittverfahren unterhalb $k$ alle Farben vereinigen.

Zudem hat das Bild des Kreisraums auf den Richtungsrahmen Rang eins. Diese Rahmen erreicht man mit Zweierschritten, da in jeder Quadratfläche die gegenüberliegenden Kanten einander aufheben und die Flächen alle parallelen Kanten verbinden. Die Zusatzkante ist ein eigener Rahmen.

## 2. Optimalität bei getrennten Armen mit mindestens zwei aktiven Richtungen

Fixiere einen festgefahrenen Zustand aus [§2.1 der Wachstumsnotiz](009_growth.md). Angenommen, der Graph ist die Vereinigung zusammenhängender Teilgraphen, die ausser zwei gemeinsamen Knoten $s,t$ disjunkt sind und keine gemeinsamen Kanten haben. In jedem Arm sei $D(C)=0$ auf allen internen einfachen Kreisen. Dann liefert Summieren ab $s$ ein eindeutiges Vektorpotential $P_i$ auf dem Arm. Jeder Schritt ändert genau eine Koordinate, die Summe der Koordinaten gibt bis auf Translation die ursprüngliche injektive Platzierung.

Schreibe $p_i=P_i(t)$ und $d_i=|\operatorname{supp}p_i|$. Fasse Arme mit identischem $p_i$ zusammen. Das Potential bleibt wohldefiniert, da es an $s,t$ übereinstimmt. Es bleiben mindestens zwei Arme, sonst wären alle Kreisvektoren null, im Widerspruch zur S-Primheit bei mehreren Rahmen. Für verschiedene verbleibende Arme gilt $d_i+d_j\ge k$, denn zwei einfache Wege von $s$ nach $t$ in diesen Armen ergeben einen einfachen Kreis mit Vektor $p_i-p_j\ne0$.

**Satz.** Sind alle $d_i\ge2$, dann $n\ge 2^a+2^b-1$. Für $k\ge4$ ist die Schranke in dieser Klasse scharf.

**Beweis.** Teile in jedem Arm die aktiven Koordinaten nichttrivial in Rot und Blau. Weitere Koordinaten teile beliebig zu. Die beiden Projektionen des Potentials liefern ein lokales Gitter. Beide Koordinaten von $s$ unterscheiden sich von denen von $t$. Benenne Zeilen und Spalten so um, dass $s=(0,0)$ und $t=(1,1)$ sind und alle übrigen Zeilen- und Spaltennamen armspezifisch bleiben. Zwischen Armen können ausser $s,t$ nur die beiden Ecken $(0,1),(1,0)$ kollidieren.

Für jede ungeordnete Zweiteilung entsprechen diese Ecken den zwei Vektoren, die $p_i$ auf der einen bzw. anderen Seite beibehalten und sonst null sind. Sei $c_i\in\{0,1,2\}$ die minimale Anzahl vorhandener solcher Ecken über alle Zweiteilungen. Die $2^{d_i-1}-1$ komplementären Paare sind disjunkt. Der Arm hat somit mindestens $c_i(2^{d_i-1}-1)$ innere Knoten.

Wäre $\sum_i c_i\le2$, könnten wir gleichzeitig die Minima wählen und durch Vertauschen der lokalen Farbrollen alle vorhandenen Ecken kollisionsfrei verteilen. Das ergäbe eine nichttriviale Turmeinbettung. Also $\sum_i c_i\ge3$.

Wähle drei der gezählten Beiträge. Entweder stammen zwei aus einem Arm und einer aus einem zweiten oder sie stammen aus drei verschiedenen Armen. Im zweiten Fall ersetze für die Abschätzung den teuersten durch eine zweite Kopie des billigsten. Für zwei Dimensionen $x\le y$ mit $x+y\ge k$ bleibt

$$n\ge 2+2(2^{x-1}-1)+(2^{y-1}-1)=2^x+2^{y-1}-1\ge2^a+2^b-1.$$

Der letzte Schritt folgt durch Ausbalancieren der Exponenten mit Summe mindestens $k-1$. Bei $W_k$ wähle $s=o,t=u$. Ein Arm ist der volle erste Würfel, der zweite besteht aus dem anderen Würfel samt Zusatzkante. Die aktiven Längen sind $a,b+1$, die Eckenzahlen zwei und eins. Damit ist die Schranke erreicht.

**Fehlerkontrolle.** Die zunächst erwogene stärkere Bedingung „zwei volle oder drei halbe Arme“ ist falsch. Ein voller und ein halber Arm reichen, wie $W_k$ zeigt. Die Zahl der benötigten Eckenvorkommen ist drei.

## 3. Was bei einem Arm mit nur einer aktiven Richtung bleibt

Für einen einzelnen Arm mit $d$ aktiven Richtungen und mindestens einem weiteren Arm gilt sogar unabhängig von der Verteilung der anderen Arme

$$ \binom{n_i}2\ge2^d-1, $$

wobei $n_i$ die Knotenzahl dieses Arms einschliesslich $s,t$ ist. Wähle eine nichtleere Teilmenge $J$ der aktiven Richtungen und projiziere auf $J$ und dessen Komplement. Identifiziere die beiden ersten Koordinatenwerte von $s,t$, damit sie in derselben Gitterlinie liegen. Falls dies keine Kollision im Arm erzeugt, lassen sich alle übrigen Knoten des Graphen mit frischen zweiten Koordinaten in diese Linie setzen. Das wäre eine nichttriviale Turmeinbettung, denn für echtes $J$ muss ein Weg von $s$ nach $t$ einen Schritt in $J$ haben, der nach der Identifikation bei Injektivität weiterhin die erste Koordinate ändert. Für volles $J$ kollidieren schon $s,t$. Jede Kollision verlangt eine Potentialdifferenz $\pm p_i|_J$, auf den anderen Koordinaten null. Verschiedene $J$ brauchen verschiedene Paare.

Hat ein Arm nur eine aktive Richtung, haben alle anderen mindestens $k-1$. Dies genügt bereits für den Exponenten $1/2$. Für die stärkere asymptotische Aussage im nächsten Abschnitt beschränkt man hier die gezählten Paare auf mittlere Teilmengen und skaliert die aktiven Koordinaten einzeln durch die Einträge von $p_i$.

## 4. Eine Dreiecksschranke für Rang eins

Sei nun der Rang $d$ aus der [Rangnotiz](009_rank.md) gleich eins, ohne Annahme an die Gestalt des Graphen. Ein Erzeuger $w$ des Kreisbildes hat in allen $h$ Rahmen von null verschiedene Einträge, da ein fehlender Rahmen gegen sein Komplement eine Turmeinbettung ergäbe. Es gilt $h\ge k$.

Lasse den letzten Rahmen blau und färbe eine nichtleere Teilmenge $J$ der übrigen $D=h-1$ Rahmen rot. Die roten und blauen Wege aus §1 der Rangnotiz liefern einen einfachen Kreisvektor $\lambda w$, $\lambda\ne0$. Der rote Weg hat daher Vektor $\lambda w|_J$. Die Abbildung

$$ z\longmapsto (z_i/w_i-z_h/w_h)_{1\le i\le D} $$

vernichtet alle Kreisvektoren und liefert auf Wegvektoren ab einem festen Ausgangspunkt ein wohldefiniertes Knotenpotential. Am Zeugenpaar ist seine Differenz $\lambda {\bf1}_J$.

Wähle für jedes $J$ mit $D/3<|J|\le2D/3$ ein solches Paar als Hilfskante. Verschiedene Träger geben verschiedene Paare. Der Hilfsgraph ist dreiecksfrei. Denn drei verschiedene nichtleere Indikatorvektoren, die mit drei von null verschiedenen Koeffizienten linear abhängig sind, müssen bis auf Umordnung von zwei disjunkten Mengen und deren Vereinigung stammen. Dazu betrachte die Koordinatenmuster einer Relation. Einzelne Einsen sind unmöglich. Ein Muster mit drei Einsen schliesst jedes Muster mit zwei Einsen aus und würde identische Mengen ergeben. Alle drei Muster mit je zwei Einsen sind über den rationalen Zahlen zusammen unmöglich. Die zwei verbleibenden Muster liefern genau die behauptete Zerlegung. Die Vereinigung zweier disjunkter mittlerer Mengen wäre aber zu gross.

Für jede Hilfskante ist die Summe ihrer Endpunktgrade höchstens $n$. Summieren und Cauchy-Schwarz liefern höchstens $n^2/4$ Hilfskanten. Daher

$$ n\ge 2\sqrt{\sum_{D/3<j\le2D/3}\binom Dj}=(1-o(1))\,2^{(h+1)/2}. $$

Die Asymptotik folgt schon aus der Varianz $D/4$ der Binomialverteilung mit Parameter $1/2$. Für ungerades $k$ hat $W_k$ genau $2^{(k+1)/2}-1$ Knoten. Innerhalb der Rang-eins-Klasse ist damit für ungerade Stufen sogar der führende Faktor asymptotisch scharf. Im Fall von §3 gilt dasselbe Argument mit $D=d_i$.

Die allgemeine untere Schranke ausserhalb dieser Klassen bleibt offen. [check_arms.py](check_arms.py) prüft kleine induzierte Teilwürfel mit Polen, ausgeschlossene Armkombinationen durch Kantenfärbung, die ganzzahlige Optimierung und die neue Konstruktion. Keine formale Verifikation oder unabhängige Begutachtung.
