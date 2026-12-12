# Zwei vorgefärbte Treffermengen für Kreisträger

Experiment 009 · 12. Dezember 2026 · Beweisentwurf

Gegeben sei ein [festgefahrener Zustand](009_growth.md) eines S-primen Graphen der Stufe mindestens $k$. Sei $\mathcal H$ die Familie der **inklusionsminimalen** nichtleeren Träger $\operatorname{supp}D(C)$ einfacher Kreise. Mehrfach vorkommende Träger werden nur einmal gezählt. Sie haben alle mindestens $k$ Elemente.

**Ergebnis.** Trifft jedes Mitglied von $\mathcal H$ höchstens $\Delta$ andere Mitglieder, so gilt mit natürlichem Logarithmus

$$ \log_2 n>\frac{k-5\ln(3e(\Delta+1))}{2}. $$

Insbesondere genügt $\ln(\Delta+1)=o(k)$ für den Exponenten $1/2$. Die Gesamtzahl der Träger, der Rang und die Grösse der Proportionalitätsklassen sind unbeschränkt. Die Schranke ist bei grosser Überlappung schwach. Sie verbessert den allgemeinen Exponenten daher nicht ohne Zusatzannahme.

## 1. Deterministisches Lemma

Färbe disjunkte Rahmenmengen $R,B$ vorab rot bzw. blau, sodass jede Menge in $\mathcal H$ beide trifft. Setze

$$ u=\min_{H\in\mathcal H}|H\setminus(R\cup B)|. $$

Dann gilt $\binom n2\ge2^u$.

Jeder rote Weg in irgendeiner Fortsetzung meidet $B$. Der Teilgraph aller Kanten ausserhalb von $B$ ist flach. Andernfalls enthielte der Träger eines nichtflachen einfachen Kreises darin ein Mitglied von $\mathcal H$ und träfe $B$. Für jedes geordnete Endpunktpaar ist der rote Wegvektor also über **alle** Fortsetzungen hinweg eindeutig, sofern ein solcher Weg existiert. Symmetrisch gilt dasselbe für Blau.

Jede Fortsetzung liefert nach [der Rangnotiz, §1](009_rank.md) ein ungeordnetes Knotenpaar mit intern disjunkten roten und blauen Wegen. Orientiere beide Wege nach derselben festen Knotenordnung. Für ein Paar, das wenigstens einmal auftritt, seien $x,y$ die beiden festen Wegvektoren. Ihre Träger sind disjunkt, und $x-y$ ist der von null verschiedene Vektor des einfachen Kreises aus den Wegen. Auf seinem Träger ist die Farbe erzwungen, sobald dieses Paar als Zeuge dienen soll. Mindestens $u$ dieser Positionen sind frei. Bei unabhängiger fairer Fortsetzung hat das Ereignis für dieses Paar Wahrscheinlichkeit höchstens $2^{-u}$. Die Summe über alle Paare ist mindestens eins.

## 2. Lokale Auswahl und eine flexiblere Variante

Wähle eine Familie $\mathcal A$ von Rahmenmengen der Grösse mindestens $r$. Jedes $H\in\mathcal H$ enthalte eine disjunkte Auswahl von Mitgliedern von $\mathcal A$ mit Gesamtgrösse mindestens $k$. Jede Menge aus $\mathcal A$ schneide höchstens $D$ andere Mengen aus dieser Familie. Dann gilt

$$ \log_2 n>\frac k2\left(1-\frac{5\ln(3e(D+1))}{r}\right). $$

Die Eingangsaussage benutzt $\mathcal A=\mathcal H$, $r=k$. Alternativ kann man aus jedem minimalen Träger genau $k$ Elemente wählen und gleiche Auswahlen zusammenfassen. Oder man verwendet kleinere Blöcke, die in vielen Trägern wiederkehren.

Setze $q=\ln(3e(D+1))/r$. Bei $5q\ge1$ ist die Behauptung trivial. Sonst färbe jeden Rahmen unabhängig mit Wahrscheinlichkeit je $q$ rot oder blau vor und lasse ihn sonst frei. Schlecht für eine Menge der Grösse $s$ ist das Fehlen einer Farbe oder mehr als $5qs$ vorgefärbte Rahmen. Die ersten beiden Ereignisse kosten je höchstens $e^{-qs}$. Für die Zahl $X$ vorgefärbter Rahmen gibt Markov angewandt auf $(5/2)^X$

$$ \Pr(X>5qs)\le (1+3q)^s(5/2)^{-5qs}\le e^{-qs}, $$

da $5\ln(5/2)-3>1$. Insgesamt ist die Wahrscheinlichkeit höchstens $3e^{-qr}=1/(e(D+1))$.

Hier reicht die elementare Form des lokalen Lemmas. Für $D\ge1$ setze $z=1/(D+1)$, dann $z(1-z)^D\ge1/(e(D+1))$. Bedingt auf das Ausbleiben beliebiger anderer schlechter Ereignisse beträgt die Wahrscheinlichkeit eines schlechten Ereignisses höchstens $z$. Induktiv nach Anzahl der Bedingungen kann man zunächst alle Nichtnachbarn bedingen, von denen das Ereignis gemeinsam unabhängig ist. Die weiteren höchstens $D$ Nachbarn kosten im Nenner nach der Kettenregel jeweils mindestens $1-z$ für ihr Ausbleiben, wobei bei jedem Faktor weniger Bedingungen vorliegen. Der Zähler ist höchstens die unbedingte Wahrscheinlichkeit. Dies zeigt die Behauptung und zugleich Positivität aller benötigten Nenner. Für $D=0$ genügt Unabhängigkeit. Es gibt also eine Wahl ohne schlechte Ereignisse.

Jeder minimale Träger trifft dann beide Farben und enthält über seine disjunkten Blöcke mindestens $(1-5q)k$ freie Rahmen. §1 und $n^2>\binom n2$ liefern die Schranke.

## 3. Konsequenzen und Grenzen

* Wenn $n\le2^{(1/2-\varepsilon)k}$, erzwingt jede solche Blockdarstellung $D+1>\exp(2\varepsilon r/5)/(3e)$. Ein Gegenbeispiel mit konstantem Exponentenverlust braucht daher schon bei beliebiger Auswahl von $k$ Rahmen je minimalem Träger exponentiell grosse lokale Überlappung.
* Bei gleich langen getrennten Armen der Länge $d\ge2$ sind die minimalen Träger alle Armpaare. Trotz beliebig vieler Arme reichen die disjunkten Richtungsmengen der einzelnen Arme als Blöcke. Deterministisch genügt sogar eine rote und eine blaue Richtung je Arm, also $u=2d-4$. Die [Orientierungsmethode](009_orientations.md) gibt hier stärkere Konstanten.
* Beim Dreieck mit drei Einzelrahmen gibt es nur einen Träger. Mit einer roten und einer blauen Vorgabe bleibt genau eine freie Stelle. Beide Farben sind im Lemma wesentlich, denn mit nur einer Vorgabe ist zunächst nur einer der beiden Wegvektoren eindeutig.

[check_pinning.py](check_pinning.py) prüft kleine Armgraphen mit sämtlichen Fortsetzungen und vergleicht die Treffermengen mit einer vollständigen Suche. Es prüft ausserdem ein Hindernis für die abstrakte Mengenmethode. Dass ein solches Mengensystem als Kreisträger eines extremalen Graphen realisierbar wäre, wird nicht behauptet.
