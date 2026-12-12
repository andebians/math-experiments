# Exaktes Minimum ohne K₄-Minor

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

**Satz.** Für $k\ge3$ ist unter einfachen zusammenhängenden S-primen Graphen ohne $K_4$-Minor die kleinste Ordnung bei Stufe mindestens $k$ und auch bei Stufe genau $k$ gleich

$$ N(k)=2^{\lfloor k/2\rfloor}+2^{\lfloor(k-1)/2\rfloor}-1. $$

Damit ist in dieser Klasse der Exponent $1/2$ scharf. Die Untergrenze setzt weder Rang eins noch eine Schranke für die Zahl der Rahmen voraus.

## 1. Reduktion ohne Annahme über den Rang

Es genügt folgende schwächere Voraussetzung anstelle der Stufe. Es gebe injektive rationale Knotenwerte und eine Kantenfärbung. Für einen Weg sei $D$ der Vektor seiner orientierten Wertdifferenzen, nach Farben summiert. Auf einfachen Kreisen sei mindestens ein $D$ ungleich null und jedes solche $D$ habe mindestens $k$ Einträge ungleich null. Wir nennen dies ein Zeugnis. Ein Teilgraph heisst flach, wenn alle seine Kreise Vektor null haben.

[Der Stillstand bei Schrittgrösse unter k](009_growth.md) liefert diese Eigenschaft. Wären alle Kreise flach, so wären die Wegsummen vom Ursprung wegunabhängig. Summieren über je eine von zwei nichtleeren Farbgruppen gäbe zwei Potentiale mit injektiver Summe bis auf eine Konstante. Jede Kante ändert genau eines, beide sind nichtkonstant, im Widerspruch zur S-Primheit. Insbesondere ist jeder zusammenhängende flache S-prime Teilgraph einfarbig.

Wähle unter S-primen Graphen ohne $K_4$-Minor mit Zeugnis einen lexikographisch kleinsten nach Knoten- und dann Kantenzahl. Er ist zweifach zusammenhängend, denn an einem Schnittknoten könnte man die Seiten auf Zeile und Spalte verteilen.

**Reduktionslemma.** Bei einer Zerlegung in zwei kantendisjunkte zusammenhängende Teile $H,R$ mit genau zwei gemeinsamen Knoten $s,t$ kann $H$ mit mindestens drei Knoten nicht S-prim sein.

Sonst ist $H$ flach, da es andernfalls selbst ein kleineres Beispiel wäre. Ersetze das einfarbige $H$ durch die Kante $st$ derselben Farbe. Gibt es diese Kante in $R$ schon, hat sie dieselbe Farbe, denn zusammen mit einem $s,t$-Weg in $H$ entstünde sonst ein Kreis mit Träger zwei. Behalte dann nur die vorhandene Kante. Der neue Graph ist ein Minor und S-prim. Jede Gitterplatzierung lässt sich auf der Linie von $s,t$ mit frischen Plätzen auf $H$ fortsetzen.

Ein einfacher Kreis, der beide Teile benutzt, besteht aus je einem Polweg. Der Weg durch $H$ hat genau den Vektor der Ersatzkante. Falls der andere Weg selbst die Ersatzkante ist, war der Kreis flach. Jeder andere solche Kreis projiziert auf einen einfachen Kreis mit demselben Vektor. Umgekehrt kann man die Ersatzkante immer durch einen Polweg in $H$ ersetzen. Also bleibt das Zeugnis erhalten, entgegen der Minimalität. Bei diesem Schritt wird keine Fortsetzbarkeit eines Rahmenkalküls vorausgesetzt.

## 2. Zweipolige Zerlegung

Wähle eine Kante als Schlusskante. Der Rest ist ein Netzwerk zwischen ihren Enden, aus Einzelkanten durch Serie und Parallelschaltung aufgebaut. Dabei teilen Serienteile nur den Verbindungsknoten, parallele Teile nur die beiden Pole.

Zur Begründung betrachte rekursiv ein Netzwerk mit Polen $s,t$, das nach Hinzufügen von $st$ zweifach zusammenhängend und ohne $K_4$-Minor ist, oder eine Einzelkante. Eine vorhandene Polkante kann ausser im Basisfall parallel abgespalten werden. Ein Schnittknoten des Netzwerks trennt genau zwei Seiten mit je einem Pol, da die Polkante den Schnitt beseitigt. Dies gibt eine Serie. Die Seiten mit ergänzter Polkante entstehen durch Verkürzen des jeweils anderen Wegs über die Gegenseite und sind wieder zweifach zusammenhängend oder Einzelkanten. Tatsächlich bleiben nach Löschen eines Knotens alle nötigen Verbindungen über die Ersatzkante möglich. Trennen beide Pole gemeinsam das Netzwerk, liefern die Komponenten mit ihren Anschlüssen parallele Teile. Mit ergänzter Polkante gilt dasselbe Verbindungsargument.

Im übrigen Fall gibt es ohne Polkante nach dem Satz von Menger zwei intern disjunkte Polwege. Ihre nichtleeren Inneren sind unter Vermeidung der Pole verbunden. Ein kürzester Verbindungsweg zwischen den Inneren ergibt zusammen mit den beiden Wegen und der ergänzten Polkante eine Unterteilung von $K_4$. Das ist ausgeschlossen.

Fasse aufeinanderfolgende gleiche Operationen zusammen. Jedes auftretende Teilnetz hat im Rest einen äusseren Polweg, und der Rest ist zusammenhängend. Dies folgt von der Schlusskante aus abwärts durch die beiden Operationen. Dasselbe gilt für eine Auswahl paralleler Zweige. Nach dem Reduktionslemma kann daher jedes Teilnetz ausser Einzelkanten mit diagonal stehenden Polen platziert werden, wie die nächste Beobachtung zeigt.

## 3. Welche Teile erzwingt die S-Primheit?

Eine Platzierung ist immer eine injektive Turmplatzierung. Nenne ein Netz **linientreu**, wenn bei ausgerichteten Polen das ganze Netz auf ihrer Linie liegt. Nenne es **stark**, wenn es zudem bei diagonalen Polen beide übrigen Rechteckecken besetzt. Einzelkanten sind stark. Jedes Teilnetz ist linientreu, denn sonst könnte man den ganzen Rest auf der Pollinie mit frischen Plätzen ergänzen. Für ein linientreues Netz ist das Fehlen einer diagonalen Platzierung gleichbedeutend mit S-Primheit. Insbesondere ist das Netz hinter der Schlusskante eine Serie. Bei mehreren parallelen Zweigen wäre schon einer zusammen mit der Schlusskante ein verbotener S-primer Teil, da der Zweig linientreu ist und es keine Doppelkanten gibt.

* Eine linientreue Serie hat genau zwei Faktoren. Drei oder mehr könnte man entlang dreier Rechteckseiten legen, gegebenenfalls mit unterteilter Seite. Die äusseren Pole wären ausgerichtet. Innere Knoten eines Faktors kann man stets auf freien Plätzen seiner Linie unterbringen.
* Beide Faktoren müssen stark sein. Fehlt bei diagonaler Platzierung eines Faktors mit Polen $s,z$ eine Ecke, setze den anderen Aussenpol $t$ auf diese Ecke und lege den zweiten Faktor auf die Linie $zt$. Dann sind $s,t$ ausgerichtet und $z$ liegt ausserhalb ihrer Linie.
* Umgekehrt ist eine Serie zweier starker Faktoren linientreu. Bei Aussenpolen in derselben Zeile müsste in beiden Faktoren die Stelle in dieser Zeile und der Spalte des Mittelknotens besetzt sein, auch wenn die Stelle ein Pol ist. Nur der Mittelknoten ist beiden gemeinsam, also liegt er in der Zeile. Beide Faktoren folgen.
* Bei diagonalen Aussenpolen kann eine solche Serie genau eine beliebig gewählte Ecke besetzen, indem der Mittelknoten dort steht und beide Faktoren auf Linien liegen. Ist ein Faktor eine Kante, ist mindestens eine Ecke erzwungen, wie im [Eckenlemma](009_corners.md). Sind beide Faktoren keine Kanten, geht es auch ohne Ecke. Wähle den Mittelknoten in neuer Zeile und Spalte und platziere beide Faktoren diagonal. Durch getrenntes Umbenennen der Koordinaten teilen die Platzierungen nur die Zeile und die Spalte des Mittelknotens, also als gemeinsamen Gitterplatz nur diesen selbst. Keine der beiden äusseren Ecken wird benutzt.

Jeder Parallelknoten ist Faktor einer Serie, also stark. Er enthält keine direkte Polkante, sonst wäre er S-prim. Seine Zweige sind Serien wie oben. Genau zwei Zweige müssen eine Ecke erzwingen. Mehr sind bei diagonalen Polen unmöglich. Bei weniger könnte man die beschriebenen Platzierungen mit höchstens einer Ecke kombinieren, indem man ausserhalb der Polzeilen und Polspalten alle Bezeichnungen zweigweise frisch wählt.

Zusätzliche Zweige ohne Eckenzwang sind ausgeschlossen. Streiche einen solchen Zweig samt Innerem. Der Parallelknoten bleibt stark, da alle übrigen Zweige linientreu sind und zwei eine Ecke erzwingen. Aufwärts bleiben alle Serien linientreu und alle zuvor durch einen Kantenfaktor erzwungenen Ecken erzwungen, also alle parallelen Vorfahren stark. Mit der Schlusskante ist der Rest S-prim. Das Reduktionslemma mit diesem Rest als $H$ und dem gestrichenen Zweig als $R$ gibt einen Widerspruch.

## 4. Auch im Innern liegende nichtflache Kreise kosten genügend Knoten

Der Graph besteht somit aus zwei starken Blöcken in Serie und der Schlusskante. Ein Block ist eine Kante oder hat zwei parallele Arme, jeder aus einer Kante und einem Kindblock in beliebiger Reihenfolge. Für die Ordnung $n_B$ und den Polabstand $d_B$ eines Blocks mit Kindern $X,Y$ gilt

$$ n_B=n_X+n_Y,\qquad d_B=1+\min(d_X,d_Y),\qquad n_B\ge2^{d_B}. $$

Die Ungleichung folgt induktiv ab der Kante. Zusätzlich hat jeder Block einen äusseren Polweg der Länge $q_B$ mit

$$ n-n_B\ge 2^{q_B-1}-1. $$

Für einen der beiden obersten Blöcke benutze den kürzesten Weg im anderen und die Schlusskante. Für $X$ benutze die Zusatzkante seines Arms und den kürzeren der beiden Wege über den äusseren Weg von $B$ oder den Geschwisterarm. Dann ist $q_X=1+\min(q_B,1+d_Y)$ und

$$ n-n_X=n-n_B+n_Y\ge2^{q_B-1}-1+2^{d_Y}\ge2^{q_X-1}-1. $$

Sind die beiden obersten Blöcke flach, so liefert jeder ihrer Polwege denselben jeweiligen Vektor. Der Kreis aus kürzesten Wegen und Schlusskante muss daher nichtflach sein. Es gilt $d_1+d_2+1\ge k$, also $n\ge2^{d_1}+2^{d_2}-1\ge N(k)$.

Andernfalls wähle einen inklusionsminimalen nichtflachen Block $B$. Seine beiden Arme sind flach und ihre gleich orientierten Polwege haben verschiedene Vektoren. Für die kürzesten Armlängen $l_1=1+d_X,l_2=1+d_Y$ gilt $l_1+l_2\ge k$. Mindestens einer der Vektoren unterscheidet sich auch vom Vektor des äusseren Wegs. Daher gilt für $L=\max(l_1,l_2)$ auch $L+q_B\ge k$. Es folgt

$$ n\ge2^{l_1-1}+2^{l_2-1}+2^{q_B-1}-1
\ge2^{L-1}+2^{k-L}-1\ge N(k). $$

Im letzten Schritt minimieren möglichst gleiche ganzzahlige Exponenten mit Summe $k-1$ die Summe der Potenzen.

Die [Eckenkonstruktion](009_corners.md) erreicht diese Ordnung bei Stufe genau $k$. Auch sie hat keinen $K_4$-Minor. Netzwerke mit ergänzter Polkante entstehen bei Parallelschaltung durch Verkleben entlang einer Kante, bei Serie durch Ankleben an ein Dreieck und Löschen überflüssiger Hilfskanten. Ein $K_4$-Minor kann nicht neu über eine trennende Clique der Grösse höchstens zwei entstehen. Mindestens zwei seiner vier disjunkten zusammenhängenden Astmengen meiden die Clique und müssen auf derselben Seite liegen. Die übrigen lassen sich auf diese Seite samt Clique einschränken, da die Clique alle benötigten Verbindungen ersetzt.

Der allgemeine Fall bleibt offen. Ein kleineres Beispiel muss einen $K_4$-Minor enthalten.
