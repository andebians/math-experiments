# Kontrollen der Zweipolstruktur

Ergänzung zu [§§2–3 des Beweisentwurfs](009_series.md). Beide Tests benötigen nur Python ab 3.10 und laufen ohne Optimierung der assert-Anweisungen.

## Alle kleinen Zerlegungen

[check_series.py](check_series.py) erzeugt hinter einer markierten Schlusskante alle einfachen Serien-Parallel-Netze ohne direkte Polkante. In einer Serie bleibt die Reihenfolge erhalten. In einer Parallelschaltung werden die Zweige sortiert, eine direkte Kante ist höchstens einmal erlaubt. Die Grössenrekursion zählt innere Knoten. In Serie kommen die Verbindungsstellen hinzu. Gezählt werden Ausdrücke, keine Isomorphieklassen.

Unabhängig von der Rekursionsform testet das Programm alle binären Kantenfärbungen bis auf Farbtausch mit frühzeitigem Abbruch. Sind zwei Knoten bereits in beiden Farben verbunden, kann keine Fortsetzung injektiv sein. Überlebt eine nichtkonstante Färbung, geben die beiden Komponentenpartitionen eine Turmplatzierung. Für die S-primen Fälle werden zusätzlich für jedes Polpaar alle nichtleeren echten Vereinigungen seiner Brücken getestet. Eine Brücke ist hier eine Komponente nach Entfernen der Pole samt ihren Anschlusskanten oder die Polkante selbst. Wegen des zweifachen Zusammenhangs schliesst jede solche Komponente an beide Pole an. Reduziert heisst, dass kein solcher Teil mit mindestens drei Knoten S-prim ist.

| Knoten | Ausdrücke | S-prim | S-prim und reduziert |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 |
| 4 | 4 | 3 | 0 |
| 5 | 19 | 12 | 2 |
| 6 | 104 | 53 | 0 |
| 7 | 610 | 253 | 5 |
| 8 | 3796 | 1282 | 0 |
| 9 | 24503 | 6750 | 18 |

In jedem Einzelfall entspricht die letzte Spalte genau dem syntaktischen Test auf zwei Blöcke in Serie hinter der Schlusskante.

## Dreiecke mit wiederholtem Kantenersatz

[check_ab.py](check_ab.py) enthält den Färbungstest und untersucht separat ein Dreieck, dessen Kanten wiederholt durch zwei parallele Zweierwege ersetzt werden dürfen. Die beiden Wege werden hier unterschieden.

**Kriterium.** Mindestens eine ursprüngliche Dreieckskante muss unverändert sein und jede der drei Seiten muss ein Block im Sinne von §4 sein. Diese Bedingungen sind zusammen äquivalent zur S-Primheit.

Zur Notwendigkeit beachte, dass jede ersetzte Seite diagonal platziert werden kann. Setze die beiden Mittelknoten auf die übrigen Rechteckecken und alle vier Teilnetze auf die jeweiligen Linien mit frischen inneren Plätzen. Sind alle drei Seiten ersetzt, können die drei ursprünglichen Knoten in paarweise verschiedenen Zeilen und Spalten liegen. Die drei Rechtecke haben paarweise nur den gemeinsamen Pol als gemeinsamen Eckplatz. Mit frischen inneren Positionen entsteht eine nichttriviale Platzierung.

Bei vorhandener Schlusskante müssen beide anderen Seiten stark sein. Jeder ersetzte starke Teil hat zwei linientreue Serienzweige mit starken Faktoren. Beide Zweige müssen eine Ecke erzwingen, also je eine noch vorhandene Kante enthalten, da ersetzte Faktoren diagonal platzierbar sind. Rekursion ergibt das Kriterium. Die Umkehrung folgt aus dem Eckenlemma.

| Knoten | Ausdrücke | S-prim |
|---:|---:|---:|
| 3 | 1 | 1 |
| 5 | 3 | 3 |
| 7 | 15 | 15 |
| 9 | 91 | 84 |
| 11 | 612 | 504 |

Beide Kontrollen betreffen die Gitterstruktur. Sie berechnen keine Stufen.

```sh
python3 -B check_ab.py
python3 -B check_series.py
```
