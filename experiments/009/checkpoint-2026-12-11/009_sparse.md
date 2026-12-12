# Der Würfelgraph als Obergraph und eine dünne Variante

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Wir setzen $a=\lfloor k/2\rfloor$, $b=\lfloor(k-1)/2\rfloor$, $N=2^a+2^b-1$. Der Graph $W_k$ aus [der Armnotiz](009_arms.md) hat zwei Würfel mit gemeinsamem Ursprung und eine Zusatzkante zwischen den fernen Ecken.

## 1. Gleichheit bei Rang eins mit einer Einzelkante

Angenommen, in einem bei Schrittgrössen unter $k$ festgefahrenen Zustand hat der Raum der Kreisvektoren Rang eins und ein Rahmen besteht aus nur einer Kante $e$. Hat ein S-primer Graph genau $N$ Knoten, so ist er für alle hinreichend grossen $k$ ein spannender Teilgraph von $W_k$. Dabei entspricht $e$ der Zusatzkante. Dieser Schluss verwendet den Klassifikationsentwurf aus [der Notiz über Mengendifferenzen](009_boolean.md).

Nach Löschen von $e$ ist der Graph zusammenhängend. Die Wegvektoren ab einem Endpunkt sind eindeutig. Am anderen Endpunkt sind $D=h-1\ge k-1$ Koordinaten aktiv, wobei $h$ die Zahl der Rahmen ist. Die binäre Abbildung aus §1 der Mengennotiz erzeugt eine vollständige Familie auf $D$ Elementen. Die dortige Formel ist strikt wachsend, also $D=k-1$. Da Bild und Urbild gleich viele Punkte haben, ist die Abbildung injektiv. Jede Kante ausser $e$ ändert somit genau ein Bit.

Die Familie mit dem ausgetauschten Mittelpunkt ist ausgeschlossen. In ihr hat $B$ Abstand mindestens $|B|$ zu jeder echten Teilmenge von $A$ und mindestens $|A|$ zu jeder echten Obermenge von $A$. Für $a,b\ge2$ ist $B$ damit isoliert, obwohl der Graph nach Löschen von $e$ zusammenhängt. Also bleibt die kanonische Familie. Ihr induzierter Würfelteil besteht aus zwei Würfeln mit einer gemeinsamen Ecke $A$. Die Enden von $e$ sind die leere und die volle Menge. Dies ist gerade die behauptete Einbettung.

## 2. Konstruktion mit genau 2N−k Kanten

Sei $H_1=Q_1$. Konstruiere $H_d$ für $d\ge2$ aus zwei Kopien von $H_{d-1}$ als Schichten des $d$-Würfels. Verbinde die beiden Schichten nur an den $d$ Punkten der Kette

$$\varnothing,\{1\},\{1,2\},\ldots,\{1,\ldots,d-1\}.$$

Die Kette liegt in beiden Schichten. Die entsprechende längere Kette ist wieder in $H_d$ enthalten. Die Rekursion $e_d=2e_{d-1}+d$ ergibt $e_d=2^{d+1}-d-2$.

**Drei Invarianten.**

1. Jeder Knoten ist vom Ursprung monoton erreichbar und erreicht die volle Menge monoton. Für einen Knoten der oberen Schicht kann man gleich am Ursprung wechseln, für einen der unteren Schicht am Ende. Die übrigen Wege liefert die Induktion.
2. Alle Kanten derselben Richtung hängen über gegenüberliegende Quadratseiten zusammen. Die neuen Verbindungskanten bilden längs der Kette eine Folge von Quadraten. Jedes dieser Quadrate verbindet zudem die beiden Kopien einer alten Richtung, und jede alte Richtung kommt auf der Kette vor.
3. Die Quadratgrenzen erzeugen den rationalen Kreisraum. Zu den internen Kreisräumen kommen $d-1$ unabhängige neue Quadrate hinzu. Ihre Projektionen auf die $d$ Verbindungskanten sind aufeinanderfolgende Differenzen und somit unabhängig. Die Dimension erhöht sich nach der Formel $|E|-|V|+1$ genau um $d-1$.

Ersetze in $W_k$ die beiden Würfel durch $H_a,H_b$. Die Zusatzkante bleibt. Der neue Graph hat genau

$$ e_a+e_b+1=2N-k $$

Kanten. In einer Turmeinbettung erzwingt Invariante 2 einheitliche Farben je Richtung. Wenn die Zusatzkante rot ist, betrachte in jeder Hälfte die Teilmenge aller blauen Richtungen. Nach Invariante 1 ist sie vom Ursprung blau erreichbar und erreicht die ferne Ecke rot. Die beiden betrachteten Knoten fallen zusammen, müssen also der Ursprung sein. Damit ist der Graph S-prim.

Invariante 3 und ein Kreis der Länge $a+b+1=k$ durch die Zusatzkante liefern die obere Stufenschranke. Für die untere Schranke schränke die Realisierung von $W_k$ auf den neuen Graphen ein. Genau dieselben formalen Farbgeraden und die Koeffizientenschranke gelten für alle verbliebenen einfachen Kreise. Der lineare Abschluss bleibt einfarbig. Alle Richtungen kommen weiterhin vor. Die Stufe ist also genau $k$.

| Stufe | Knoten | Kanten in W_k | Kanten nach Ausdünnung |
|---|---:|---:|---:|
| 7 | 15 | 25 | 23 |
| 8 | 23 | 45 | 38 |
| 9 | 31 | 65 | 53 |
| 10 | 47 | 113 | 84 |
| 11 | 63 | 161 | 115 |
| 12 | 95 | 273 | 178 |

## 3. Kantenschranke bei Fortpflanzung durch Quadrate

Für $k\ge5$ sei $G$ ein zusammenhängender spannender Teilgraph von $W_k$ mit $M$ Kanten. Die Zusatzkante liege auf einem Kreis, alle $k$ Richtungen seien vorhanden (die Zusatzkante zählt als eigene Richtung), und jede Richtung sei über gegenüberliegende Quadratseiten verbunden. Dann $M\ge2N-k$.

Orientiere die Würfelkanten aufsteigend. Sei $U$ der von Quadratgrenzen aufgespannte Unterraum des rationalen Kantenraums. Kein Quadrat enthält die Zusatzkante, denn ein Kreis durch sie hat mindestens Länge $k$. Damit $\dim U\le M-N$, weil mindestens ein Kreis ausserhalb von $U$ liegt.

Projiziere $U$ auf die Kanten einer einzelnen Richtung. Die Projektionen der Quadratgrenzen sind die Differenzen gegenüberliegender Kanten bis auf Vorzeichen. Wegen der vorausgesetzten Verbindung haben sie in Richtung $i$ Rang $m_i-1$, mit $m_i$ Kanten dieser Richtung. Insgesamt summieren sich die Projektionsränge zu $M-k$. Andererseits kann man eine Basis von $U$ aus Quadratgrenzen wählen. Jeder Basisvektor hat in genau zwei Richtungen nichtverschwindende Projektion. Somit

$$ M-k\le 2\dim U\le 2(M-N), $$

wie behauptet. Die Konstruktion aus §2 erreicht Gleichheit. Die Schranke setzt die Fortpflanzung durch Quadrate voraus. Es ist offen, ob andere Mechanismen dieselbe S-Primheit mit weniger Kanten erzwingen.

## 4. Kontrollen

[check_sparse.py](check_sparse.py) erzeugt $H_d$ bis Dimension 13, prüft die Kanten, die Existenz kleinerer und grösserer Nachbarn an allen nötigen Stellen und verbindet gegenüberliegende Quadratseiten per Union-Find. Für die zusammengesetzten Graphen werden die Grössen bis Stufe 17 und alle binären Kantenfärbungen bis auf Farbtausch bis Stufe 6 geprüft. Das Programm importiert [check_arms.py](check_arms.py). Der Konstruktionsbeweis in §§2–3 ist vom asymptotischen Resultat in §1 unabhängig.
