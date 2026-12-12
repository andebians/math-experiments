# Einordnung der arithmetischen Reduktion

Experiment 009 · Literaturstand der gezielten Suche vom 12. Dezember 2026

**Fragestellung.** Kann eine einzige explizite S-prime Graphenfamilie das Auflisten aller nichtdegenerierten rationalen S-Einheiten-Nullsummen bis zu einer vorgegebenen Länge übernehmen? Der [neue Beweisentwurf](009_bridge.md) gibt zwei solche Familien. Eine davon besteht aus Graphen ohne K₄-Minor.

## Abgrenzung

* Die [ältere Recherche in §13](../NOTE.md) ordnet das Endlichkeitskriterium Evertse und Győry sowie die Gitterbedingung der Literatur zu S-primen Graphen zu. Auf die Endlichkeit allein wird kein Neuheitsanspruch gestützt.
* Győry, Hajdu und Tijdeman, [Representation of finite graphs as difference graphs of S-units, II](https://math.unideb.hu/sites/default/files/inline-files/ght2_final%20%281%29.pdf), §§6–7, behandeln insbesondere effektive Bestimmung unter Zusammenhangsbedingungen an Dreiecke bzw. Hilfsgraphen. Hier sind zusätzliche S-Einheiten-Differenzen auf Nichtkanten erlaubt. Für die neue Reduktion ist gerade die Gegenrichtung vom Auflisten der Graphenrealisierungen zum Lösen beliebig langer Gleichungen wesentlich.
* Ćustić, Hajdu, Kreso und Tijdeman, [On conjectures and problems of Ruzsa concerning difference graphs of S-units](https://math.unideb.hu/sites/default/files/inline-files/chkt150128%20%281%29.pdf), untersuchen unter anderem nichtdegenerierte induzierte Kreise. Die Übersetzung von Kreisen in Nullsummen ist etabliert. Ein einzelner langer Kreis liefert im Allgemeinen keine endliche Liste aller Realisierungen, wenn entartete Lösungen zugelassen sind.
* [Hexagon 2612.00881v1](https://hexagonmath.org/pdf/2612.00881v1), Theorem 3.1, leitet die effektive Aufzählung in beliebiger Stelligkeit aus einem angekündigten effektiven Teilraumsatz ab. [Hexagon 2612.01090v1](https://hexagonmath.org/pdf/2612.01090v1) behandelt Normformen und zerlegbare Formen auf derselben Grundlage. Hier werden die angekündigten Voraussetzungen nicht als bewiesen verwendet. Die Zerlegung in minimale Teilsummen und das Zusammenziehen bekannter Verhältnisse sind keine neuen Prinzipien.

## Was hier über die älteren Notizen hinausgeht

Die [frühere Konstruktion](009_levels.md) erlaubt eine endliche Familie von Identifikationen und Zusatzkanten. Der neue Entwurf verwendet für jede Länge einen einzigen vorab festgelegten Graphen. Bei einer Kollision ermöglicht eine minimale vorzeichenbehaftete Relation zwei Rechnungen kleinerer Länge. Die Verdopplung bleibt für $2\in S$ in der Einheitengruppe. Eine Zweierbewertung erlaubt auch die umgekehrte Anpassung auf genau die gewünschte Länge. Das liefert quantitative Höhenschranken in beiden Richtungen.

Gezielt gesucht wurde nach S-unit difference graphs, nondegenerate cycles, graph representations, S-prime graphs, effective enumeration und arbitrary arity, auch in Kombination mit den genannten Autoren. In den eingesehenen Arbeiten fand sich keine entsprechende wechselseitige Reduktion mit einer festen Familie ohne K₄-Minor. Dies ist ein begrenzter negativer Suchbefund. Insbesondere ist weder die Priorität der einzelnen Bewertungstricks noch die Neuheit des Gesamtsatzes unabhängig bestätigt.

**Forschungspriorität.** Die arithmetische Äquivalenz und die Extremalfrage sollten getrennt begutachtet werden. Die erste bleibt auch bei einem anderen Wert von $f(k)$ bestehen. Der Exponent misst die Kosten einer bestimmten Herleitungsregel in Knoten, keine allgemeine Rechenkomplexität.
