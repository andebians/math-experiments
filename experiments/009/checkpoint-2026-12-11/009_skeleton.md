# Lokale Projektionen auf einem beliebigen Grundgraphen

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

**Satz.** Gegeben sei ein S-primer Graph auf $n$ Knoten mit einem [Zeugnis für k](009_series.md) wie beim Stillstand aus [009_growth.md](009_growth.md). Er entstehe aus einem schleifenlosen Multigraphen auf $t\ge2$ Grundknoten durch Ersetzen jeder Kante durch ein zusammenhängendes, bezüglich des Zeugnisses flaches Netz zwischen ihren Enden. Innere Netzknoten sind privat. Einzelkanten sind erlaubt. Dann gilt

$$ k\le 2\log_2 n+t-2. $$

Damit gilt der Exponent $1/2$ für $t=o(k)$, ohne Einschränkung der Parallelkanten, des Rangs oder der Minoren des Grundgraphen. Anders als im [Fall ohne K₄-Minor](009_series.md) ist hier die Flachheit der einzelnen Netze eine Voraussetzung. Für $t=2$ siehe die schärferen [Armschranken](009_arms.md).

## 1. Kosten einer Grundkante

Orientiere die Grundkanten beliebig. Da das Netz zu $e$ flach ist, hat jeder gerichtete Polweg denselben Vektor $p_e$. Setze $d_e=|\operatorname{supp} p_e|\ge1$. Jeder einfache Grundkreis, auch ein Zweierkreis, hebt sich zu einem einfachen Kreis. Insbesondere hat jede von null verschiedene Kreissumme Trägergrösse mindestens $k$. Sind alle Grundkreissummen null, sind durch Integration erst auf dem Grundgraphen, dann in den Netzen alle Kreise flach.

Zunächst dürfen wir annehmen, dass jedes Netz mit inneren Knoten mindestens eine der beiden weiteren Ecken bei jeder diagonalen Polplatzierung besetzt, oder gar keine diagonale Platzierung hat. Denn erlaubt ein Netz eine Diagonale ohne weitere Ecken, so ist der Rest S-prim. Jede nichttriviale Platzierung des Rests liesse sich erweitern, bei ausgerichteten Polen auf ihrer Linie, sonst mit frischen Koordinatennamen ausser denen der Pole. Der Rest ist zusammenhängend, da ein S-primer Graph mit Zeugnis keinen Schnittknoten hat und jedes Netz einen äusseren Polweg besitzt.

Ist dieser Rest nichtflach, lösche das Netz samt Innerem und wiederhole mit unveränderter Grundknotenmenge. Ein Beweis für die kleinere Ordnung genügt. Ist er flach, so ist er einfarbig. Sein Polvektor hat Trägergrösse eins und unterscheidet sich von dem des Netzes. Also $d_e\ge k-1$. Für jede nichtleere Teilmenge der $d_e$ Richtungen projiziere das Netzpotential auf diese Menge und ihr Komplement und identifiziere die beiden ersten Polkoordinaten. Dies muss eine Kollision erzeugen, sonst läge eine nichttriviale Platzierung mit ausgerichteten Polen vor, die sich auf den Rest fortsetzen liesse. Bei der vollen Menge kollidieren schon die Pole, bei einer echten Teilmenge treten Kanten beider Richtungsgruppen auf. Jedes kollidierende Paar unterscheidet sich in genau der gewählten Richtungsmenge. Damit $\binom n2\ge 2^{k-1}-1$, was den Satz liefert.

Nach diesen Löschungen hat jedes Netz mindestens $2^{d_e-1}-1$ innere Knoten. Für $d_e=1$ ist das trivial. Sonst projiziere sein Vektorpotential auf jede nichttriviale Zweiteilung des Trägers und teile inaktive Richtungen beliebig zu. Diese Platzierung ist injektiv wegen der injektiven Summe der Koordinaten. Mindestens eine der beiden Ecken ist besetzt. Ihr Potential relativ zum Startpol ist die Einschränkung von $p_e$ auf eine der beiden Seiten. Verschiedene ungeordnete Zweiteilungen liefern verschiedene innere Knoten. Insbesondere

$$ d_e\le 1+\log_2(n-1),\qquad
d_e+d_f\le2\log_2 n\quad(e\ne f), $$

denn $n\ge2^{d_e-1}+2^{d_f-1}$.

## 2. Ein Wald mit wenigen Richtungen

Angenommen $k>2\log_2 n+t-2$. Starte mit einem leeren Wald auf den Grundknoten und der leeren Richtungsmenge $T$. Solange eine Kante zwischen verschiedenen Waldkomponenten höchstens eine Trägerrichtung ausserhalb von $T$ hat, füge sie ein und vereinige $T$ mit ihrem Träger. Bei $c$ verbleibenden Komponenten gilt $|T|\le t-c$.

Jede Komponente ist einschliesslich aller ihrer inneren Grundkanten flach. Jeder Fundamentalkreis besteht aus Waldkanten und einer weiteren Kante $e$. Seine Trägergrösse ist höchstens $|T|+d_e$. Für $n\ge3$ gilt $1+\log_2(n-1)\le 2\log_2 n-1$ wegen $4(n-1)\le n^2$. Damit ist die Summe null. Bei $c=1$ wäre alles flach.

Auch der Teil auf je zwei benachbarten Komponenten $A,B$ einschliesslich **aller** Kanten dazwischen ist flach. Ergänze die beiden Bäume um eine erste Verbindung $e$. Für jede weitere Verbindung $f$ hat der Fundamentalkreis Trägergrösse höchstens

$$ |T|+d_e+d_f\le t-2+2\log_2 n<k. $$

Also lassen sich die Vektoren auf diesem Teil integrieren. Diese Rechnung behauptet keine globale Wegunabhängigkeit.

## 3. Lokale Platzierungen verträglich machen

Gib jeder Komponente eine eigene Zeile und jedem Grundknoten eine weltweit eigene Spalte. Bringe alle Netze innerhalb einer Komponente mit frischen Plätzen in ihrer Zeile unter.

Für jedes benachbarte Komponentenpaar integriere separat wie oben. Ausserhalb von $T$ ist das Potential auf den Grundknoten jeder Komponente konstant. Die beiden Konstanten unterscheiden sich in mindestens zwei Richtungen, sonst hätte die Waldsuche nicht geendet. Wähle **eine** dieser Richtungen als Zeile und alle übrigen zusammen als Spalte. Auf den Grundknoten ergibt das genau zwei Zeilen und lauter verschiedene Spalten. Innerhalb einer Komponente folgt dies aus Injektivität und konstanter Zeile, zwischen den Komponenten aus der zweiten verschiedenen Richtung.

Benenne die Zeilen und Spalten auf den Grundknoten wie vorgegeben um, mit frischen übrigen Namen je Paar. Übernimm nur die Platzierungen der Verbindungsnetze. Verschiedene Paare können sich höchstens in Zeile und Grundspalten einer gemeinsamen Komponente treffen. Deren Schnittplätze sind bereits durch die dortigen Grundknoten besetzt. Kein innerer Knoten kann dort stehen, weil die lokale Platzierung injektiv ist und alle diese Grundknoten enthält. Die zuvor auf Linien platzierten inneren Netzknoten haben ohnehin private Spalten.

Dies ergibt eine injektive Turmplatzierung mit mindestens zwei Zeilen und zwei Spalten. Der Widerspruch beweist die Behauptung.

**Präzisierung.** Hat die Waldsuche nach den eventuellen Löschungen mindestens zwei Komponenten, genügt in der Schranke sogar $|T|$ anstelle von $t-2$. Im zusammenhängenden Fall erhält man direkt $k\le |T|+\max_e d_e$. Die Zahl der tatsächlich benutzten Richtungen ist somit oft aussagekräftiger als die Zahl der Grundknoten.
