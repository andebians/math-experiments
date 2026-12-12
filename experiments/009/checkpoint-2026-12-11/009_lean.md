# Lean-Prüfung der Eckenkonstruktion und der arithmetischen Reduktion

Experiment 009 · 12. Dezember 2026

Die drei Dateien verwenden Lean 4.24.0 mit Std ohne Mathlib. Die Nachweise sind allgemein in den Listenlängen. Auch bei gleichen Listeneinträgen sind die Bits verschiedener Positionen unabhängig.

## Reproduktion

Kopiere [Bridge.lean](Bridge.lean), [Recovery.lean](Recovery.lean) und [Corners.lean](Corners.lean) in ein leeres Verzeichnis und führe dort aus

```sh
lean --version
export LEAN_PATH=.
lean -o Bridge.olean Bridge.lean
lean -o Recovery.olean Recovery.lean
lean Corners.lean
```

Die Dateien geben mit `#print axioms` die Abhängigkeiten der Hauptsätze aus. Die lokale Prüfung verwendete Lean 4.24.0, Commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.

## Was die Sätze aussagen

Alle Namen liegen im Namensraum `Bridge`.

| Satz | Geprüfter Inhalt |
|---|---|
| `padding` | Bei ungeradem ausgezeichnetem Term bleibt eine minimale ganzzahlige Nullsumme nach beliebig vielen Aufspaltungen minimal. Sind die Teilmengensummen der übrigen Positionen verschieden, bleibt auch diese Eigenschaft erhalten. |
| `placement` | Unter diesen Voraussetzungen ist die Platzierung der beiden am Ursprung verklebten Würfel injektiv. Die Schlusskante hat den gewünschten Wert. Jede gerichtete Kantendifferenz ist bis auf Vorzeichen ein Term der verlängerten Liste. |
| `collision` | Bei gegebener Gleichheit der Summen auf P und Q und nichtleerem Q gibt es für jeden ausgezeichneten Restterm r eine kürzere minimale Gleichung mit r und einem verdoppelten P-Term. Die Eingabeliste ist bereits mit r zuerst und den Blöcken P, Q und Rest angeordnet. |
| `sparse_recovery` | Auch bei Beschränkung auf die [Eckenkonstruktion](009_corners.md) ist die Platzierung injektiv. Die Differenzen bleiben in jeder unter Verdopplung und Negation abgeschlossenen erlaubten Menge, die die Eingabeterme enthält. Jeder ursprüngliche Term ist nach gemeinsamer Skalierung um 2 hoch d bis auf Vorzeichen eine Kantendifferenz oder deren Doppeltes. |
| `corner_lemma` | Für jede injektive Turmplatzierung eines Blocks sind beide gemischten Eckplätze belegt. Stimmen die Pole in einer Koordinate überein, ist diese Koordinate auf dem Block konstant. |
| `sparse_prime` | Bei jeder injektiven Turmplatzierung der gesamten dünnen Konstruktion ist mindestens eine der beiden Koordinaten konstant. |

Die beiden letzten Sätze benötigen laut Lean keine Axiome. Die übrigen vier melden nur `propext`, `Classical.choice` und `Quot.sound`.

## Verbindung zur mathematischen Formulierung

`Mask xs` ist ein Bit je Listenposition. `Minimal` verlangt Summe null und erlaubt nur die leere oder volle Maske mit Summe null. `Sep` verlangt Injektivität aller Teilmengensummen. `Vertex a b` besteht aus Maskenpaaren mit mindestens einer leeren Maske. Das Paar leerer Masken ist der gemeinsame Ursprung. `CornerStep` erlaubt den Wechsel der ersten Koordinate nur bei leerem oder vollem Rest und rekursiv die inneren Kanten beider Schichten. `Sparse` fügt die Schlusskante hinzu. Die angegebene Orientierung genügt, da die Gitterbedingung symmetrisch ist.

Im [arithmetischen Beweis](009_bridge.md) kann man rationale Terme durch Multiplikation mit einem gemeinsamen Nenner und Entfernen eines gemeinsamen Zweierfaktors ganzzahlig machen und einen ungeraden Term als Schlusswert wählen. Eine Halbierung mit anschliessender globaler Verdopplung lässt diesen Wert unverändert und verdoppelt alle alten Richtungen. Genau diesen Schritt iteriert `pad`.

## Offene Formalisierung

Die rationale Normalisierung, die Gewinnung der Fallunterscheidung samt Umordnung und minimaler vorzeichenbehafteter Relation, die vollständige Induktion über die Lösungslisten und die Höhenabschätzungen sind noch nicht formalisiert. Ebenso fehlen die Rückrichtung über die Kreisbasis, die Stufenbestimmung und die allgemeine untere Schranke [ohne K₄-Minor](009_series.md). Die Lean-Sätze belegen daher noch nicht die gesamte arithmetische Äquivalenz oder die Minimalität der Konstruktion.
