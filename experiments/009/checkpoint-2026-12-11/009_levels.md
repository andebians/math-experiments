# Jede Stufe ab drei kommt vor

**Experiment 009 · Beweisentwurf, 11. Dezember 2026**

Bezugsrahmen ist [NOTE.md, §12.1](../NOTE.md). Die Stufe bezieht sich auf den dort definierten Kalkül, insbesondere auf einfache Kreise. Die Primzahlmenge darf mit dem Graphen variieren. Die nachstehenden Beweise benötigen keine Suche.

## 1. Hauptsatz

Für jedes $k\ge3$ gibt es einen S-primen Graphen $G_k$ mit

$$\operatorname{Stufe}(G_k)=k,\qquad |V(G_k)|=2^{\lfloor k/2\rfloor}+2^{\lceil k/2\rceil}-2.$$

Für $k=3$ kann man auch einfach das Dreieck nehmen. Die Formel gilt für die folgende einheitliche Konstruktion.

Setze $p=\lfloor k/2\rfloor$, $q=k-p$. Nimm zwei disjunkte Würfelgraphen $Q_p,Q_q$ und identifiziere ihre leeren Mengen zu $s$ und ihre vollen Mengen zu $t$. Sonst wird nichts identifiziert. Die Knoten eines Würfels sind die Teilmengen seiner Richtungsmenge, die Kanten fügen ein Element hinzu. Die Richtungsmengen $L,R$ sind disjunkt und bilden zusammen $[k]$. Die Kantenzahl ist $m=p2^{p-1}+q2^{q-1}$.

| k | Würfel | Knoten | Kanten |
|---|---|---:|---:|
| 3 | 1 und 2 | 4 | 5 |
| 4 | 2 und 2 | 6 | 8 |
| 5 | 2 und 3 | 10 | 16 |
| 6 | 3 und 3 | 14 | 24 |
| 7 | 3 und 4 | 22 | 44 |
| 8 | 4 und 4 | 30 | 64 |

Die Balance der Dimensionen dient der Grösse. Der Beweis funktioniert für jede positive Aufteilung $p+q=k$. Bei $p=1$ ist der Graph ein Würfel mit einer langen Diagonale. Für diesen Spezialfall ist die S-Primheit bereits durch Hellmuth, Gringmann und Stadler, [Diagonalized Cartesian products of S-prime graphs are S-prime](https://doi.org/10.1016/j.disc.2011.03.033), abgedeckt. Die hier betrachtete Stufe ist eine zusätzliche arithmetische Frage. Es wird keine Priorität für die Graphenkonstruktion beansprucht.

## 2. Warum der Graph S-prim ist

Eine Turmeinbettung ist eine injektive Platzierung in einem Zeilen-Spalten-Gitter, bei der jede Kante genau eine Koordinate ändert. Färbe sie nach der geänderten Koordinate rot oder blau. S-Primheit bedeutet, dass stets nur eine Farbe vorkommt. Mehr als zwei Koordinaten kann man nötigenfalls in zwei Gruppen zusammenfassen.

In einem injektiv platzierten Quadrat haben gegenüberliegende Kanten dieselbe Farbe. Bei zwei Farben muss jede mindestens zweimal auftreten, da eine einmalige Änderung nicht rückgängig gemacht werden könnte. Zwei aufeinanderfolgende Änderungen derselben Farbe müssten dann bereits zum Ausgangspunkt zurückführen. Also alternieren die Farben. Durch benachbarte Quadrate erhält jede Würfelrichtung eine einheitliche Farbe.

Sei $I$ die Menge roter Richtungen. Betrachte die beiden Knoten

$$u=I\cap L\text{ im linken Würfel},\qquad v=I\cap R\text{ im rechten Würfel}.$$

Beide sind von $s$ auf rein roten Wegen erreichbar und von $t$ auf rein blauen Wegen. Leere Wege sind erlaubt. Also stimmen sie in beiden Koordinaten überein. Die einzigen gemeinsamen Knoten der Würfel sind $s,t$. Folglich ist $I$ leer oder ganz $[k]$. Das beweist S-Primheit.

## 3. Obere Schranke im Rahmenkalkül

Für eine feste Realisierung sind die Kanten in Rahmen aufgeteilt, innerhalb derer die Differenzenverhältnisse bereits bestimmt sind. Anfangs ist jede Kante allein. Auf einem einfachen Kreis werden die orientierten Kantendifferenzen je Rahmen summiert. Eine minimale verschwindende Gruppe von Rahmentermen erlaubt deren Vereinigung. Die Anzahl der beteiligten Rahmen ist die Schrittgrösse.

**Hilfssatz.** Hat ein S-primer zusammenhängender Graph eine rationale Kreisbasis aus einfachen Kreisen der Länge höchstens $c$, so ist seine Stufe höchstens $c$.

Solange mindestens zwei Rahmen vorliegen, kann nicht jeder Rahmen auf jedem Basiskreis einzeln Summe null haben. Sonst schränke man die Kantendifferenzen auf einen Rahmen und auf sein Komplement ein, jeweils mit null ausserhalb. Beide Vektoren summieren sich auf jedem Kreis zu null, weil die Basiskreise den Kreisraum erzeugen. Beide sind also Gradienten von Potentialen. Das Potentialpaar ist injektiv, da seine Summe bis auf eine Konstante die ursprüngliche Platzierung ist. Es wäre eine nichttriviale Turmeinbettung.

Wähle daher auf einem Basiskreis einen nichtverschwindenden Rahmenterm und eine minimale Nullsumme durch diesen Term. Sie enthält mindestens zwei und höchstens $c$ Rahmen. Iteration reduziert die Rahmenzahl bis auf eins. Der lineare Abschluss kann diesen Prozess nur verkürzen.

In jedem Würfel erzeugen die Quadratflächen den Kreisraum. Zum Beispiel kann man in einem geschlossenen Richtungswort benachbarte verschiedene Schritte durch Addition einer Quadratgrenze vertauschen und gleiche aufeinanderfolgende Schritte wegkürzen. Jede Richtung kommt gerade oft vor. Die beiden internen Kreisräume haben disjunkte Kantenträger und zusammen Kodimension eins im gesamten Kreisraum, wie $|E|-|V|+1$ zeigt. Ein Weg von $s$ nach $t$ in jedem Würfel, jeweils jede Richtung genau einmal, ergibt zusammen einen weiteren einfachen Kreis der Länge $k$. Er ist unabhängig von den internen Kreisen, da sein linker Anteil allein einen nichtverschwindenden Rand hat. Für $k\ge4$ folgt die obere Schranke. Für $k=3$ zerlegt die gemeinsame Diagonale das Quadrat in zwei Dreiecke, die eine Basis bilden.

## 4. Untere Schranke einschliesslich linearem Abschluss

Setze $B=2m+1$ und

$$w_i=B^{i-1}\ (1\le i<k),\qquad w_k=-\sum_{i<k}w_i.$$

Wähle als $S$ die Primteiler von $B|w_k|$. Setze links $x_A=\sum_{i\in A}w_i$, rechts $x_D=-\sum_{i\in D}w_i$. Beide Vorschriften stimmen auf $s,t$ überein. Die orientierten Kanten einer Richtung haben bis auf Vorzeichen stets Wert $w_i$.

**Ziffernlemma.** Für ganze $|b_i|\le m$ gilt

$$\sum_i b_i w_i=0\quad\Longrightarrow\quad b_1=\cdots=b_k.$$

Nach Einsetzen von $w_k$ sind die Koeffizienten $b_i-b_k$ betragsmässig kleiner als $B$. Modulo $B$ verschwindet daher $b_1-b_k$ als ganze Zahl. Division durch $B$ und Wiederholung liefern die Behauptung.

Innerhalb eines Würfels kann eine Differenz zweier Teilmengensummen nur verschwinden, wenn ihre Koeffizienten alle null sind, da die Richtungen des anderen Würfels fehlen. Zwischen den Würfeln erfordert eine Gleichheit die Nullsumme auf $A\cup D$. Das ist nur für die leere und volle Menge möglich. Die Platzierung ist also injektiv. Eine gemeinsame Verschiebung und Skalierung zur Normierung ändert das Argument nicht.

Färbe jede Kante mit ihrer Richtung. Jede verschwindende orientierte Teilmenge eines einfachen Kreises hat Koeffizienten $|b_i|\le m$, da keine Kante wiederholt wird. Fehlt eine Farbe, so verschwindet nach dem Ziffernlemma die Summe in jeder Farbe einzeln.

**Warum der Abschluss keine Abkürzung liefert.** Führe unabhängige formale Variablen $W_1,\ldots,W_{k-1}$ ein und setze $W_k=-\sum_{i<k}W_i$. Dieselben Teilmengenformeln geben ein formales Knotenpotential. Somit gelten alle Kreisgleichungen identisch. Die $k$ Geraden $\mathbb Q W_i$ sind paarweise verschieden, auch für $k=3$.

Induktiv bleiben bei Schrittgrössen kleiner als $k$ alle Rahmen einfarbig und alle benutzten homogenen Gleichungen formal gültig. Anfangs ist das klar. Eine Gruppe von weniger als $k$ einfarbigen Rahmen lässt eine Farbe aus. Wenn sie verschwindet, verschwindet sie farbweise. Eine minimale solche Gruppe enthält daher nur eine Farbe. Die konkret bestimmten Verhältnisse innerhalb dieser Farbe sind genau die formalen Vorzeichenverhältnisse. Auch eine verschwindende Einzelgruppe liefert eine formale Identität.

Schliesslich bleibt jede Linearkombination von Kanten eines Rahmens auf dessen formaler Geraden. Keine Kante einer anderen Farbe kann aus den bisher gültigen Identitäten als Vielfaches davon folgen. Äquivalent kann man nach Normierung die formalen Potentiale durch den Wert der Normierungskante teilen. Das Verhältnis zweier verschiedener Farben bleibt eine nichtkonstante rationale Funktion. Somit bewahrt auch der lineare Abschluss die Invariante.

Alle $k$ Farben kommen vor. Mit Schrittgrössen unter $k$ lässt sich diese Realisierung also nicht in einen einzigen Rahmen bringen. Zusammen mit §3 ist der Hauptsatz bewiesen.

## 5. Zusatzresultat für die arithmetische Kodierung

Die Untergrenze verwendete eine speziell gewählte Lösung. Bei einer beliebigen nichtdegenerierten Nullsumme $u_1+\cdots+u_k=0$ in $U_S$ können Teilmengensummen innerhalb eines Würfels gleich sein. Beispielsweise geben zwei gleiche Summanden denselben Nachbarn von $s$. Deshalb folgt aus dem Hauptsatz allein keine universelle Kodierung auf dem unveränderten Graphen.

**Satz für $2\in S$.** Für jedes $k\ge4$ gibt es eine effektiv konstruierbare endliche Familie S-primer Graphen der Stufe höchstens $k$, auf denen zusammen jede nichtdegenerierte $k$-Termlösung auf einem markierten einfachen $k$-Kreis erscheint. Die vollständigen normierten Realisierungslisten der Familie und die projektiven nichtdegenerierten Lösungslisten für alle Längen $3,\ldots,k$ sind uniform ineinander überführbar, wenn man die Familien für alle diese Längen vereinigt. Für Länge drei nimmt man das Dreieck.

**Konstruktion.** Verwende die Teilmengensummen aus §4 mit $u_i$ statt $w_i$. Identifiziere Knoten gleichen Werts. Zwischen den Würfeln entstehen keine neuen Identifikationen, denn das wäre eine echte verschwindende Teilsumme. Innerhalb eines Würfels bleiben vergleichbare verschiedene Mengen getrennt, aus demselben Grund. Jedes Quadrat bleibt ein Quadrat oder seine beiden mittleren Knoten fallen zusammen. Im zweiten Fall ergänze die Kante zwischen unterer und oberer Ecke. Die beiden Inkremente sind gleich, die neue Differenz ist daher $\pm2u_i\in U_S$. Es entsteht ein Dreieck. Mehrfachkanten werden als eine Kante behandelt.

Die Familie wird ohne Kenntnis der Lösungen erzeugt. Enumeriere alle Partitionen der beiden Würfel, die vergleichbare verschiedene Mengen nie identifizieren. Verklebe ausschliesslich die beiden Endpunkte zwischen den Würfeln und ergänze die beschriebenen Dreiecke. Markiere den Kreis zweier fester maximaler Ketten. Er bleibt einfach. Seine orientierten Differenzen tragen in der konstruierten Realisierung die ursprünglichen Terme bis auf Reihenfolge. Es genügt, eine Reihenfolge je Würfel festzulegen, da man alle Permutationen der Ausgabe bilden kann.

**S-Primheit.** Das Quadratargument aus §2 funktioniert weiterhin. Auf gefalteten Quadraten erzwingt das ergänzte Dreieck eine einzige Farbe. Die Farben lassen sich deshalb auf die ursprünglichen Würfelrichtungen zurückziehen. Der Widerspruch über $u,v$ aus §2 bleibt gültig, da die beiden Würfel nur $s,t$ gemeinsam haben. Alle ergänzten Kanten liegen in Dreiecken und tragen ebenfalls die erzwungene Farbe.

**Warum die Stufe höchstens $k$ bleibt.** Die projizierten Flächen müssen nach den Identifikationen keine Kreisbasis mehr bilden. Stattdessen verwende alle erhaltenen Quadrate, ergänzten Dreiecke und alle Kreise aus zwei maximalen Ketten. Angenommen, jeder Rahmen habe auf jedem dieser Kreise einzeln Summe null. Färbe einen Rahmen rot und den Rest blau. In einem Quadrat muss bei gemischter Färbung jedes gleichfarbige Paar gegenüberliegen, denn zwei benachbarte Kanten mit Summe null verletzen die Injektivität. Jedes Dreieck ist einfarbig. Jede ursprüngliche Richtung erhält folglich eine feste Farbe.

Für die roten Teilmengen $u,v$ aus §2 wähle in beiden Würfeln maximale Ketten, die zuerst alle roten Richtungen verwenden. Auf dem gemeinsamen Kreis ist die rote Teilsumme genau $x_u-x_v$. Sie muss null sein. Injektivität erzwingt $u=v$, also wie zuvor eine einzige Farbe. Damit gibt es bei mehreren Rahmen stets einen zulässigen Vereinigungsschritt der Grösse höchstens $k$.

**Effektive Rückrichtung.** Zerlege für jede Realisierung jede der eben genannten Kreissummen in minimale Nullsummen. Verbinde Kanten desselben Blocks. Wären die Blöcke nicht zusammenhängend, hätte jede Komponente auf jedem dieser Kreise einzeln Summe null, im Widerspruch zum selben Farbargument. Daher ist jedes Verhältnis zu einer festen Normierungskante ein Produkt von höchstens $|E|-1$ Verhältnissen aus Blöcken der Länge höchstens $k$. Zweierblöcke liefern Vorzeichen. Aus den angegebenen Lösungslisten entstehen so endlich viele Kandidaten, die man durch Potentialbildung und Injektivität filtert. In Gegenrichtung liest man die markierten Kreise aus, verwirft entartete Tupel und normiert und permutiert den Rest.

Die Bedingung $2\in S$ betrifft die ergänzten Dreiecke. Der Hauptsatz in §1 benötigt keine solche Vorgabe. Für grössere $k$ wird hier keine Reduktion aller kürzeren Gleichungen auf die längste allein behauptet.

## 6. Kontrollen und Grenzen

Mit Python ab 3.9 führt `python3 check_levels.py` die Kontrollen aus. Für $k=3,\ldots,14$ prüft das Programm Grösse, Injektivität, Differenzen, alle binären Richtungsfärbungen und den Rang der angegebenen Erzeuger modulo zwei. Für $k=3$ prüft es Quadrat plus Dreieck als Erzeuger, die kürzere Dreiecksbasis folgt direkt aus der Diagonale. Für $k=3,4,5,6$ wurden ausserdem 3, 6, 65 und 380 einfache ungerichtete Kreise samt ihren Kantenteilmengen bis auf Komplement geprüft. Für 111 kleine primitive Nullsummen prüft es die gemeinsamen Endpunkte und 757 gefaltete Quadratvorkommen.

Diese Kontrollen dienen der Fehlersuche. Sie ersetzen weder den Beweis noch eine unabhängige Prüfung. Die Aussage betrifft die Schrittgrösse des angegebenen Kalküls. Sie beweist keine allgemeine algorithmische Härte, keine Minimalität der Knotenzahlen und keine unbedingte effektive Lösung beliebig langer S-Einheitengleichungen.
