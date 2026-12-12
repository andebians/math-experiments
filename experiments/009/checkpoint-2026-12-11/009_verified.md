# Ein fester Graph pro Länge genügt

Experiment 009 · 12. Dezember 2026 · Formaler Stand der [arithmetischen Reduktion](009_bridge.md)

**Hauptsatz.** Sei $S$ eine endliche Liste von Primzahlen mit $2\in S$, sei $k\ge3$. Der dünne [Eckengraph](009_corners.md) $G_k$ besteht aus zwei Blöcken der Dimensionen $\lfloor k/2\rfloor$ und $\lfloor(k-1)/2\rfloor$ mit gemeinsamem Ursprung und einer Schlusskante zwischen den fernen Polen. Dann gelten beide folgenden Aussagen.

1. Eine vollständige endliche Liste seiner normierten Realisierungen liefert für jedes $2\le j\le k$ die vollständige Liste der normierten nichtdegenerierten Nullsummen von $j$ rationalen S-Einheiten.
2. Eine vollständige endliche Liste der normierten nichtdegenerierten Nullsummen von **genau** $k$ rationalen S-Einheiten liefert die vollständige Liste der normierten Realisierungen von $G_k$.

[Main.lean](Main.lean) enthält den Satz `Bridge.all_lengths`. Eingabe ist in jeder Richtung eine Liste, die mindestens eine Normierung jedes gesuchten Ausgangsobjekts enthält. Die Ausgabe ist durch ein genaues Mitgliedschaftskriterium spezifiziert. Wiederholungen sind erlaubt. Für die Graphenrichtung ist die Reihenfolge der Kanten durch [arcs](Arcs.lean) festgelegt.

**Tragweite.** Die Übertragung braucht keinen allgemeinen effektiven Teilraumsatz. Sie liefert aus sich heraus auch keine vollständige Ausgangsliste. Die Suchräume der bewiesenen Listenverfahren sind bereits bei kleinen Parametern sehr gross. Für eine praktische Implementierung wäre eine wesentlich stärkere Einschränkung der Kandidaten nötig.

## Was die Listen bedeuten

* [Fixed.lean](Fixed.lean) definiert die Einheitengruppe durch Startwert 1, Negation sowie Multiplikation und Division durch die Einträge von S. [Smooth.lean](Smooth.lean) beweist für die elementare Primzahldefinition über Teiler, dass der ausführbare Test am gekürzten Zähler und Nenner genau diese Gruppe erkennt.
* Eine Nullsumme ist geordnet. Eine echt verschwindende Teilsumme mit dem ersten Term hätte eine nichtleere verschwindende Ergänzung im Rest. Deshalb prüft [QMinimal](Rational.lean) bei Gesamtsumme null nur nichtleere Teillisten des Rests. Wiederholte Werte behalten ihre Positionen.
* Eine Realisierung ist eine injektive Abbildung der Knoten nach $\mathbb Q$ mit S-Einheiten auf den gerichteten Kantendifferenzen. Nichtkanten bleiben frei. Die Ausgabe besteht aus Differenzen in der Reihenfolge von `arcs k`. [Decode.lean](Decode.lean) rekonstruiert aus einer gültigen Zeile die Platzierung bis auf Translation. Die erste Kante ist die Schlusskante.
* In beiden Fällen bedeutet Normieren, durch einen beliebigen Eintrag der Zeile zu dividieren. Die Filter in [CheckTerms.lean](CheckTerms.lean) und [Filters.lean](Filters.lean) liefern alle solchen Normierungen. Für einen festen Pivot darf man anschliessend auf Zeilen mit einer 1 an dieser Position einschränken. [Rows.lean](Rows.lean) zeigt, weshalb ein einziger Pivot je Eingabeobjekt genügt.

## Verbesserte Höhenübertragung

$QNear(N,x,y)$ bedeutet, dass es zwei von null verschiedene ganze Zahlen $a,b$ mit $|a|,|b|\le N$ und $ax=by$ gibt. Für die vorkommenden nichtverschwindenden Werte ist dies die übliche multiplikative Höhenschranke für $x/y$. Die Schranken werden für **alle Paare** der jeweiligen Zeile vorausgesetzt. Aus einer Schranke für normierte Einzeleinträge erhält man durch Quadrieren eine Paarschranke.

* Gilt für die Graphenquotienten die positive ganzzahlige Schranke $N$, so gilt für die Quotienten einer minimalen Nullsumme der Länge $2\le j\le k$ die Schranke $(4^{j+1}N)^j$. Siehe `height_through` in [Main.lean](Main.lean).
* Aus der positiven ganzzahligen Gleichungsschranke $N$ für genau $k$ Terme folgt für die Graphenquotienten $(4N)^M$ mit $M=3\cdot2^{\lfloor k/2\rfloor-1}+3\cdot2^{\lfloor(k-1)/2\rfloor-1}-3$. Siehe `fixed_transfers` in [Fixed.lean](Fixed.lean). [Arcs.lean](Arcs.lean) beweist die Listenlänge $M$. Beim eindimensionalen Block fallen die beiden Schichtwechsel zusammen und werden nur einmal gezählt.

In logarithmischer Form liefert die erste Richtung $j\log N+j(j+1)\log 4$. Der Faktor vor der logarithmischen Graphenhöhe wächst linear statt wie $3^{j-3}$ in der früheren Abschätzung. Für kleine Längen kann die alte Abschätzung günstiger sein. Die zweite Richtung hat grössere Konstanten als der informelle Kreisbasisbeweis.

## Beweisidee

[Bounds.lean](Bounds.lean), [Split.lean](Split.lean) und [Transfer.lean](Transfer.lean) arbeiten mit markierten ganzzahligen Termen. Terme mit hinreichend kleinem Quotienten müssen gleich markiert sein. Ist die rote Teilsumme einer Nullsumme ungleich null, wählt man nach gemeinsamer Zweierkürzung einen ungeraden ersten Term. Bei verschiedenen Teilmengensummen im Rest liefern [Bridge.lean](Bridge.lean) und [Recovery.lean](Recovery.lean) eine Realisierung. Die Graphenschranke zwingt dann einheitliche Markierungen. Sonst erhält man aus zwei gleichen Teilmengensummen nach Entfernung der Überschneidung zwei disjunkte Teile P und Q mit gleicher Summe. Man wählt Q nichtleer. Auf P minus Q sowie auf zweimal P plus dem Rest gelten kürzere Gleichungen. Erhalten beide die rote Summe null, so auch das Original. Der entscheidende Vorteil ist, dass die Induktion auch entartete Nullsummen behandelt. Die erforderliche Nähe verliert pro Stufe nur einen Faktor vier. Eine Kette von Quotienten innerhalb der ursprünglichen Liste beendet den Beweis.

In der Gegenrichtung zeigt [Balance.lean](Balance.lean), dass die Gleichungsschranke auf kurzen Nullsummen das separate Verschwinden der Farben erzwingt. [Routes.lean](Routes.lean) integriert die roten Wegsummen in beiden Blöcken. [Converse.lean](Converse.lean) erhält daraus eine Gitterplatzierung. Die S-Primheit aus [Corners.lean](Corners.lean) zwingt die Farben auf den Kanten zur Übereinstimmung. [Equivalence.lean](Equivalence.lean) überträgt die ganzzahligen Aussagen nach $\mathbb Q$. Der gemeinsame Nenner muss selbst keine S-Einheit sein, da die erlaubte Menge für jeden Nenner zurückgezogen wird. [Palette.lean](Palette.lean) übersetzt die Höhenschranken in endliche Kandidatenmengen.

## Prüfung und Grenzen

Mit Lean 4.24.0 und der mitgelieferten Std im Verzeichnis dieser Notiz genügt

```sh
sh verify_lean.sh
```

[Das Skript](verify_lean.sh) baut nur aus den 21 Quelldateien in einem frischen Verzeichnis, behandelt Warnungen als Fehler und führt die 18 Tests aus [Smoke.lean](Smoke.lean) aus. Die Prüfung des Hauptsatzes meldet nur `propext`, `Classical.choice` und `Quot.sound`. Das Eckenlemma und die S-Primheit kommen ohne Axiome aus. Die Listenverfahren sind definiert und ihre Korrektheit ist bewiesen. Die Tests betreffen überschaubare Bausteine, keine vollständige Ausführung der enormen Kandidatensuche.

Die [Literatureinordnung](009_prior.md) bleibt vorläufig. Die formale Prüfung erfasst weder die Neuheit noch die allgemeine Exponentenvermutung, die exakte Rahmenstufe oder die [Minimalität ohne K₄-Minor](009_series.md). Sie setzt diese Resultate nicht voraus. Auch die Identifikation der rekursiven Graphenfamilie als K₄-minorfrei ist hier nur informell begründet.
