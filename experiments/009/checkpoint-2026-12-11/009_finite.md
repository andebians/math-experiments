# Geschachtelte Mengendifferenzen bis Dimension acht

Arbeitsnotiz zu [009_boolean.md](009_boolean.md) · 12. Dezember 2026

**Rechnergestütztes Ergebnis.** Eine vollständige Familie muss für jedes $J\subseteq[D]$ ein geschachteltes Paar $P\subseteq Q$ mit $Q\setminus P=J$ enthalten. Die minimale Grösse $L(D)$ ist für $2\le D\le8$ genau $2^{\lfloor D/2\rfloor}+2^{\lceil D/2\rceil}-1$. Neu gegenüber dem früheren Lauf sind die Dimensionen sieben und acht. Es wird kein Startwert für den asymptotischen Beweis abgeleitet.

| D | L(D) | C++ Suchknoten unterhalb des Minimums | Python Suchknoten unterhalb des Minimums |
|---|---:|---:|---:|
| 2 | 3 | siehe [alter Test](check_boolean.py) | siehe alter Test |
| 3 | 5 | 6 | 0 |
| 4 | 7 | 9 | 3 |
| 5 | 11 | 14 | 12 |
| 6 | 15 | 44 | 44 |
| 7 | 23 | 3 305 | 4 631 |
| 8 | 31 | 31 092 | nicht ausgeführt |

Für die [getrennten Arme](009_arms.md) schliesst dies die Ausnahme mit einer aktiven Koordinate nun bis einschliesslich Stufe 9. Denn bei mindestens $k-1$ aktiven Koordinaten im anderen Arm genügt Projektion auf $k-1$. Insbesondere sind 23 Knoten bei Stufe 8 und 31 bei Stufe 9 in dieser Klasse minimal. Dasselbe gilt bei Rang eins mit einem Einzelkantenrahmen. **Nicht** gezeigt ist Minimalität unter allen S-primen Graphen oder eine Klassifikation aller minimalen Mengenfamilien.

## Vollständigkeit der Suche

1. Die volle Differenz erzwingt die leere und die volle Menge. Für jede Differenz $[D]$ ohne ein einzelnes Element $i$ braucht man entweder die Menge $\{i\}$ oder deren Komplement. Für $D\ge3$ sind dies $2D$ verschiedene Mengen. Ordne die Elemente danach, ob nur der Singleton, nur das Komplement oder beides in der Zielfamilie ist. Die drei Anzahlen $a,b,c$ mit $a+b+c=D$ und $a\le b$ genügen dank Permutationen und globaler Komplementbildung. Alle laut diesem Fall fehlenden Mengen sind verboten. Der alte Test behandelt $D=2$ ohne diese Unterscheidung.
2. Für eine fehlende Differenz $J$ sind alle möglichen Paare genau $(P,P\cup J)$ mit $P\subseteq[D]\setminus J$. Verzweige über alle zulässigen Paare, die ins Restbudget passen. Ist in einem abgearbeiteten Zweig nur ein neuer Endpunkt nötig gewesen, ist jede Erweiterung mit diesem Endpunkt bereits untersucht. Der C++-Prüfer verbietet ihn in nachfolgenden Geschwisterzweigen. Der Python-Prüfer verzichtet darauf.
3. Sind noch $r$ Plätze frei, zähle für jede erlaubte neue Menge die Zahl der momentan fehlenden Differenzen, die sie zusammen mit schon gewählten Mengen erzeugt. Die Summe der $r$ grössten Zahlen plus $\binom r2$ ist eine obere Schranke. Die letzte Zahl deckt alle Paare zweier neuer Mengen ab. Mehrfachzählung macht die Schranke höchstens schwächer. Sind weniger neue Mengen verfügbar, werden fehlende Zahlen als null behandelt.
4. Der C++-Prüfer verwendet diese Schranke für $r\le11$ und verzweigt nach möglichst wenigen Alternativen. Der Python-Prüfer verwendet sie für $r\le6$ und geht nach absteigender Grösse der Differenzen vor. Beide prüfen die obere Schranke konkret. In Python wird ein Zeuge gesucht, in C++ die kanonische Familie direkt überprüft. Python zählt nur rekursive Aufrufe nach der ersten Budgetprüfung, daher null Knoten bei $D=3$.

## Nachrechnen

Aus diesem Verzeichnis mit Python ab 3.10 und GCC mit libstdc++ (wegen der Erweiterung `_Find_first`). Die Programme benötigen keine Daten und keine weiteren Bibliotheken.

```sh
python3 -B check_boolean7.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check_boolean8.cpp -o check_boolean8
./check_boolean8
```

Der C++-Lauf wurde zusätzlich mit `-O2 -fsanitize=undefined -fno-sanitize-recover` wiederholt. Beide Läufe ergaben die gleiche Tabelle. Die Programme teilen den mathematischen Ansatz. Der Sanitizer prüft keine mathematische Vollständigkeit.
