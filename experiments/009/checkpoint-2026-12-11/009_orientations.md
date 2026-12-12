# Orientierung der geteilten Klassen als Code

Experiment 009 · 12. Dezember 2026 · Beweisentwurf zu [proportionalen Koordinaten](009_parallel.md)

**Satz.** Im festgefahrenen Zustand aus [der Wachstumsnotiz](009_growth.md) teile die Proportionalitätsklassen in zwei Familien. In der ersten habe jede Klasse mindestens $b\ge2$ Rahmen. Auf jedem nichtflachen einfachen Kreis seien höchstens $a<k$ aktive Rahmen aus der zweiten Familie. Dann gilt

$$ \boxed{\binom n2\ge\tfrac12(2^b-2)^{(k-a)/b}}. $$

Die zweite Familie darf auch andere Ausnahmen als Einzelklassen umfassen. Bei $a=o(k)$ und $b=3$ verbessert sich der garantierte Exponent der Knotenzahl von $\log_2(3)/6$ auf $\log_2(6)/6\approx0.43083$. Für $b=4$ ergibt sich $\log_2(14)/8\approx0.47592$. Bei $b=2$ liefert diese Formel nur den allgemeinen Exponenten $1/4$.

## 1. Eindeutigkeit der Orientierung

Setze $K=k-a$. Färbe die Rahmen jeder Klasse der ersten Familie unabhängig gleichverteilt unter den nichtkonstanten binären Färbungen. Die zweite Familie darf beliebig fest gefärbt sein. Die erste Familie ist wegen eines nichtflachen Kreises nicht leer. Also gibt es nach [der Rangnotiz, §1](009_rank.md) stets ein Paar mit einem roten und einem blauen Weg, intern disjunkt wählbar.

Fixiere ein solches mögliches Knotenpaar und eine Orientierung. Für eine Klasse $B$ der ersten Familie normiere die Wegkoordinaten mit den Proportionalitätsfaktoren wie in [§2 der vorigen Notiz](009_parallel.md). Die normierten Werte ändern sich bei Wegwechsel nur um eine gemeinsame additive Konstante. Der rote Weg ist auf blauen Rahmen null und umgekehrt. Somit bestimmt das Knotenpaar diejenigen Klassen $T$ der ersten Familie, in denen zwei verschiedene normierte Werte auftreten. Alle anderen dieser Familie tragen auf beiden Wegen nur Nullen. In jeder Klasse aus $T$ ist die ungeordnete Farbteilung vorgegeben, mit zwei Orientierungen. Die beiden Orientierungen geben verschiedene rote Wegvektoren, da der rote Vektor genau auf der roten Seite dieser Klasse von null verschieden ist. Auf dem Kreis aus den zwei intern disjunkten Wegen ist der Träger in der ersten Familie genau die Vereinigung von $T$. Also ist $W=\sum_{B\in T}|B|\ge K$.

Wähle $J\subseteq T$ mit $\sum_{B\in J}|B|<K$. Fixiere alle Farben ausserhalb von $J$, insbesondere auch in den inaktiven Klassen. **Höchstens eine** Wahl der Orientierungen auf $J$ kann das Paar zum Zeugen machen. Denn in der Vereinigung zweier roter Wege für zwei solche Wahlen kann kein einfacher Kreis eine Klasse der ersten Familie ausserhalb von $J$ aktivieren. Dort fehlt stets mindestens ein Rahmen, der in beiden Färbungen blau ist. Bei Aktivität müssten alle Rahmen der Klasse aktiv sein. Jeder nichtflache einfache Kreis hätte damit weniger als $K+a=k$ aktive Rahmen, ein Widerspruch. Folglich ist die Vereinigung flach und die roten Wegvektoren stimmen überein. Dies erzwingt alle Orientierungen auf $J$.

Eine untere Trägerschranke für den gesamten linearen Kreisbildraum wird dabei nicht verwendet.

## 2. Auswertung

Schreibe $s_B=|B|$, $w(T)=\sum_{B\in T}\log_2(2^{s_B-1}-1)$. Für das feste Paar ist die Wahrscheinlichkeit nach §1 höchstens

$$ 2^{-w(T)-|J|}. $$

Der erste Faktor erfasst die vorgegebenen ungeordneten Teilungen, der zweite die Orientierungen in $J$. Anders als beim Antikettenargument kann diese zweite Ersparnis exponentiell sein.

Ordne $T$ nach aufsteigender Grösse und nimm als $J$ das längste Anfangsstück mit Gewicht strikt unter $K$. Mit $m=|T|$ gilt $|J|+1\ge Km/W$, denn das nächste Anfangsstück erreicht Gewicht $K$ und hat Durchschnitt höchstens $W/m$. Da $w(T)\ge0$,

$$ w(T)+|J|\ge\frac K W(w(T)+m)-1
=\frac K W\sum_{B\in T}\log_2(2^{s_B}-2)-1
\ge\frac K b\log_2(2^b-2)-1. $$

Die letzte Ungleichung folgt aus der Monotonie von $1+\log_2(1-2^{1-s})/s$ für $s\ge2$. Summieren über alle Paare ergibt den Satz.

**Lokale Variante.** Statt der Gewichtsschranke für $J$ genügt, dass kein nichtflacher einfacher Kreis alle seine aktiven Klassen der ersten Familie in $J$ hat. Bei einheitlicher Grösse $b$ kann man immer $\lceil K/b\rceil-1$ Orientierungen einsparen. Für $W=K$ bleiben bei festgehaltenen inaktiven Klassen höchstens zwei komplementäre Orientierungsmuster.

[check_orientations.py](check_orientations.py) prüft die numerische Abschätzung mit ganzen Zahlen und die Eindeutigkeit über tatsächliche farbige Wege in kleinen Armgraphen. Diese Beispiele prüfen die Umkehrung der Farben und die Rolle der inaktiven Klassen. Sie ersetzen keinen Beweis für beliebige Graphen.
