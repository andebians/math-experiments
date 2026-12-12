# Proportionale Koordinaten und getrennte Färbungen

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Wir verwenden [die Rangnotiz](009_rank.md), §1. In einem festgefahrenen Zustand der Stufe mindestens $k$ ist $V$ der Raum der Kreisvektoren auf den verbleibenden Rahmen. Für eine Richtung des Graphen steht hier keine geometrische Annahme zur Verfügung. Die folgende Bedingung wird an den Koordinatenfunktionalen auf $V$ geprüft.

## 1. Klassen und Gewicht

Kein Koordinatenfunktional auf $V$ ist identisch null. Andernfalls hätten die auf diesen Rahmen eingeschränkten Kantendifferenzen auf jedem Kreis Summe null, ebenso die komplementären Differenzen. Die beiden Potentiale gäben eine nichttriviale Turmeinbettung wie in [der Wachstumsnotiz](009_growth.md), §3.2.

Zerlege die Rahmen in Klassen $B$ proportionaler Funktionale. Innerhalb von $B$ schreibe $z_i=\lambda_i z_B$ für $z\in V$ mit festen $\lambda_i\ne0$ und einem gemeinsamen Funktional $z_B$. Jeder Kreisvektor ist in einer Klasse entweder überall null oder überall von null verschieden. Gibt es mindestens zwei Klassen, so gilt für jede Klasse

$$\beta_B=\sum_{i\in B}\lambda_i\ne0.$$

Sonst hätten die auf diese Klasse beschränkten Differenzen auf jedem Kreis Summe null. Die Potentiale dieser Klasse und ihres Komplements wären wieder eine nichttriviale Turmeinbettung.

Betrachte zunächst ausschliesslich Klassen der Grösse mindestens zwei. Färbe in jeder Klasse unabhängig und gleichverteilt unter allen $2^{|B|}-2$ nichtkonstanten Rot-Blau-Färbungen. Für einen Träger $T$ aus Klassen definiere

$$ w(T)=\sum_{B\in T}\log_2(2^{|B|-1}-1). $$

## 2. Ein Endpunktpaar bestimmt die aktiven Klassen

Fixiere ein ungeordnetes Knotenpaar mit einer festen Orientierung und einen Referenzweg mit Vektor $p$. Auf jedem Weg zwischen diesen Endpunkten haben die normierten Beiträge in Klasse $B$ die Form

$$ D_i/\lambda_i=p_i/\lambda_i+\alpha_B. $$

Betrachte rote und blaue Wege wie in §1 der Rangnotiz, mit Vektoren $x$ und $y$. Auf roten Koordinaten gilt $y_i=0$, auf blauen $x_i=0$. Weil beide Farben in jeder Klasse auftreten, ergeben sich nur folgende Möglichkeiten.

- Sind alle $p_i/\lambda_i$ in der Klasse gleich, so sind $x,y$ dort beide null.
- Treten genau zwei verschiedene Werte auf, müssen die beiden Wertemengen die beiden Farben bilden. Es bleiben nur zwei Orientierungen. Die Differenz $x-y$ ist dort überall aktiv.
- Mehr als zwei verschiedene Werte schliessen ein solches Wegpaar aus.

Die Menge $T$ der aktiven Klassen hängt damit allein vom Endpunktpaar ab. Sie ist der Klassenträger eines nichtverschwindenden einfachen Kreisvektors. Insbesondere $\sum_{B\in T}|B|\ge k$.

## 3. Schranke ohne Beschränkung des Rangs

Für mindestens zwei Klassen ist die Wahrscheinlichkeit eines Zeugen an diesem Paar höchstens

$$ 2^{-w(T)}\frac{\binom{|T|}{\lfloor |T|/2\rfloor}}{2^{|T|}}. $$

Zunächst kosten die verlangten Zweiteilungen zusammen den Faktor $2^{-w(T)}$. Bedingt darauf sind ihre Orientierungen unabhängige faire Vorzeichen. Die Summe der Einträge von $x-y$ muss null sein. Damit ist eine vorzeichenbehaftete Summe aus den positiven Zahlen $|\beta_B|$ mal dem Abstand der zwei Werte in $B$ gleich null. Die Mengen der positiven Vorzeichen bilden eine Antikette. Jede trifft genau den Anteil $1/\binom{|T|}{j}$ der maximalen Ketten der Teilmengenordnung, wenn ihre Grösse $j$ ist. Jede Kette trifft die Antikette höchstens einmal. Dies liefert den Binomialfaktor, der insbesondere höchstens $1/2$ ist.

Sei $w_*$ das Minimum von $w(T)$ über die nichtverschwindenden einfachen Kreisvektoren. Jede Färbung hat einen Zeugen. Summieren über Endpunktpaare liefert

$$ \boxed{\binom n2\ge 2^{1+w_*}}. $$

Bei genau einer Klasse entfällt der Vorzeichenfaktor, und die Rangnotiz liefert ohnehin die stärkere Bündelschranke mit Einzelrahmen.

**Folgerung.** Wenn die kleinste Klassengrösse $b$ gegen unendlich geht, gilt $n\ge2^{k/2-o(k)}$, unabhängig von Rang und Rahmenzahl. Denn für $s\ge b\ge2$ ist $\log_2(2^{s-1}-1)\ge s-2\ge s(1-2/b)$. Dasselbe gilt, falls auf jedem nichtverschwindenden einfachen Kreis nur $o(k)$ aktive Klassen liegen, gleichmässig über die Kreise.

**Beispiel.** Bei mindestens drei gleich langen Armen der Länge $a\ge2$ sind die Klassen genau die Arme. Jeder nichtverschwindende einfache Kreis benutzt zwei Arme. Daher

$$ \binom n2\ge (2^a-2)^2/2,\qquad n\ge 2^a-1. $$

Das gilt auch für beliebig viele Arme. Allgemeiner haben zwei kürzeste Klassen der Grössen $a,b$ mit mindestens zwei aktiven Klassen je Kreis die Schranke $\binom n2\ge (2^a-2)(2^b-2)/2$. Für $a=b=2$ ist diese schwach.

## 4. Einzelrahmen

Bei Klassen der Grösse eins kann man deren Farben unabhängig fair ziehen und für alle grösseren Klassen wie zuvor vorgehen. Solange mindestens eine grössere Klasse existiert, sind alle so erzeugten Färbungen nichtkonstant. Die Menge der aktiven **grösseren** Klassen bleibt durch das Endpunktpaar bestimmt. Ohne den Vorzeichenfaktor ergibt sich $\binom n2\ge2^{w_*}$, wobei die Summe nur die grösseren Klassen zählt. Daher reicht es für den Exponenten $1/2$ auch, wenn jeder nichtverschwindende einfache Kreis gleichmässig nur $o(k)$ aktive Klassen einschliesslich Einzelrahmen hat.

## 5. Kontrolle und Grenzen

[check_parallel.py](check_parallel.py) zählt für sieben kleine Armfamilien die zulässigen Färbungen der affinen Wegbedingungen exakt. Es prüft für jedes Knotenpaar die Schranke und für die Vereinigung die Abdeckung aller getrennten Färbungen. Der Test verwendet die Richtungsrahmen der expliziten Realisierungen. Er prüft keine beliebigen Graphen und ersetzt keinen Beweis.

Für allgemeine Graphen ist offen, wie viele kleine Klassen ein Kreis tragen muss. Die Aussage gibt keine allgemeine Verbesserung des Exponenten $1/4$ ohne Zusatzannahme.
