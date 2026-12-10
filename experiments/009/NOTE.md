# Experiment 009: Welche Graphen erzwingen endlich viele S-Einheiten-Realisierungen?

**Arbeitsnotiz (Deutsch).** Stand: 2026-12-10, etwa 11:20 CET; am Nachmittag nach einer Gegenlesung korrigiert und um die Befehle in Abschnitt 11 ergänzt (`logs/DECISIONS.md`). Erste Fassung 00:12–00:55 CET, Fortsetzung ab 01:03 CET (neu: Abschnitte 12 und 13; geändert: 0, 2, 8, 9, 10, 11). Fortsetzung 2 ab 08:26 CET: Stufe 6 (Abschnitt 12.7, §0 Punkt 8). Ab 09:22 CET: A_n in der Zusatznotiz `NOTE_An.md` (§0 Punkt 9), dort ab 09:50 CET auch Satz B (A₅-Kodierung). Entscheidungen stehen in `logs/DECISIONS.md`. Bis 2026-12-10 privat; am 2026-12-10 gegen 14:40 CET auf Wunsch des Nutzers zur Ablage als Experiment 009 in `andebians/math-experiments` freigegeben, ohne die Fremdtexte aus `lit/`.

## 0. Ergebnis (Stand nach der Fortsetzung)

Die Neuheitsprüfung in Abschnitt 13 überholt die Punkte 1 und 2 der ersten Fassung.

1. **Endlichkeit ist im Kern bekannt.**
   - "Starr" (keine Turm-Einbettung) heißt in der Graphentheorie **S-prim**: Lamprey–Barnes 1981 ("quasiprime"), Klavžar–Lipovec–Petkovšek 2002. Jede "plotting" eines solchen Graphen ist trivial.
   - Der arithmetische Teil von Satz 2 folgt aus dem Endlichkeitskriterium von Evertse–Győry 1988 (Acta Arith. 50, Thm 2′) für die zerlegbare Form ∏_{uv∈E}(X_u − X_v).
   - Neu ist, soweit gefunden, nur die ausdrückliche Verbindung zwischen S-Einheiten-Graphen und S-primen Graphen.
   - Mit Hellmuth 2013 folgt: "R_S(G) endlich für jedes S" zu entscheiden ist **coNP-vollständig**.
2. **Satz 1** (festes S ≠ ∅): R_S(G) ist genau dann unendlich, wenn G eine S-Turm-Einbettung besitzt. Das ist im Kern bekannt (Evertse–Győry 1988 Thm 3; Beweis von GHT II Thm 5.1). Die Form mit zwei Koordinaten wurde nicht gefunden.
3. **Erste Hindernisse für Effektivität.** K₂,₃ ist äquivalent zur 4-Term-Gleichung (Satz 4). F₇ ist äquivalent zur 5-Term-Gleichung (Satz 5). Die Klasse (1,1,1,1,−4) fehlt nur der alternierenden Konstruktion (Nachtrag zu Satz 5).
   - Der Endlichkeitsteil von Satz 4 ist bekannt (EGST 1988).
   - Die effektiven Äquivalenzen wurden nicht gefunden.
   - In der Familie A_n basischer S-primer Graphen (KLP 2002) ist K₂,₃ = A₃ und F₇ = A₄.
4. **Stufen (Abschnitt 12; neu, soweit geprüft).** Die Stufe ist die größte Termzahl, die eine Herleitung aus Kreisgleichungen braucht. Ein S-unabhängiger Beweiser zeigt obere Schranken.
   - Alle starren Graphen bis 9 Knoten haben Stufe ≤ 5.
   - Die fünf Restgraphen der ersten Fassung haben Stufe 4, 4, 4, 4, 3. Sie sind also **keine neuen 6-Term-Bausteine**.
   - Unbedingte Folge: Hat S höchstens zwei Primzahlen, so ist R_S(G) für jeden starren Graphen bis 9 Knoten effektiv aufzählbar (Baker, Vojta, Bajpai–Bennett).
5. **Basische S-prime Graphen bis 9 Knoten** sind genau K₃, K₂,₃, F₇ sowie drei Graphen auf 9 Knoten: A₅, ``H?B@`zI`` und ``H?`FBqs``. Alle drei brauchen laut Beweiser 5 Terme und enthalten kein F₇.
   - A₅ kodiert jede nichtdegenerierte 5-Term-Klasse, ohne Ausnahme (NOTE_An.md, Satz B, rechnergestützt). Für ``H?B@`zI`` gibt es nur die Probe (451/452 mit alternierender Konstruktion).
   - A_n: Der Beweiser zeigt Stufe 5 für 4 ≤ n ≤ 7, mit Zeugen auch nach unten (NOTE_An.md §6). Für **alle** n ≥ 4 reichen fünf Terme nach Satz A in NOTE_An.md. Die naheliegende Vermutung "A_n entspricht der (n+1)-Term-Gleichung" ist falsch.
6. **Alpöge:** `FourTermEquation` ist nur angekündigt (`sorry`) und wirkt nur bedingt. Sie macht alle Graphen der Stufe ≤ 4 für jedes S effektiv; bis 9 Knoten sind das alle starren Graphen außer 68. Der Wert der Notiz liegt in den unbedingten Teilen.
7. **Praktisch vollständig aufgezählt** (normierte, beschriftete Realisierungen):
   - S={2}: K₂,₃ hat 30, F₇ hat 236.
   - S={3}: K₂,₃ hat 6, F₇ hat 0 (Parität).
   - S={2,3}: K₂,₃ hat 18108, gestützt auf die publizierte Liste von Bajpai–Bennett und unabhängig durch eine Kastensuche bestätigt.

8. **Stufe 6 kommt vor (Fortsetzung 2, Abschnitt 12.7).**
   - Unter den zweifach zusammenhängenden, dreiecksfreien starren Graphen mit 10 Knoten hat keiner Stufe 6. Graphen mit Dreiecken wurden bei 10 Knoten nicht geprüft.
   - Mit 11 Knoten hat der Beweiser Stufe 6 bei 5 Graphen, darunter 3 basische.
   - Für ``J???FAW`b{?`` und ``J??E@_KBv`?`` zeigen explizite {2,3}-Realisierungen, dass **keine** Herleitung mit ≤ 5 Termen existiert. Diese beiden haben also Stufe genau 6.
   - Für |S| ≤ 2 reicht die bekannte Effektivität (k ≤ 5) für diese Methode dort nicht mehr.
   - Mit 12 Knoten (dreiecksfrei, zweifach zusammenhängend) gibt es **keine Stufe 7**: Alle 323962 starren Graphen haben Stufe ≤ 6, 314555 davon über Verklebe-Zertifikate, die übrigen 9407 über den Beweiser.
9. **A_n für alle n (NOTE_An.md).** Lemma 4 gilt schon für die Kreise einer Kreisbasis (Lemma 4′). A_n hat eine Basis aus Vierer- und Fünferkreisen.
   - Daraus folgt: R_S(A_n) ist für jedes n aus 3-, 4- und 5-Term-Schranken effektiv aufzählbar, mit Koeffizienten 1.
   - Unbedingt gilt das für |S| ≤ 2.
   - A₅ kodiert die 5-Term-Gleichung ohne Ausnahme (Satz B). Für 2 ∈ S gilt also auch: R_S(A₅) effektiv ⟹ 5-Term-Schranken.

Endlichkeit, effektive Höhenschranke und praktische Aufzählung werden unten getrennt; die Tabelle steht in Abschnitt 8.

## 1. Präzise Fassung

- **S-Einheiten.** S ist eine endliche Menge von Primzahlen, U_S = {±∏_{p∈S} p^{e_p} : e_p ∈ ℤ}. Insbesondere ist U_∅ = {±1}.
- **Graphen.** G = (V, E) ist endlich, einfach und zusammenhängend mit |V| ≥ 2.
- **Realisierung.** Eine Realisierung ist ein injektives x: V → ℚ mit x_u − x_v ∈ U_S für jede Kante uv. Für Nichtkanten gibt es keine Bedingung.
- **Äquivalenz.** x ~ x′ ⟺ es gibt ε ∈ U_S und β ∈ ℚ mit x′ = εx + β. R_S(G) bezeichnet die Menge der Klassen.
- **Normierung.** Fixiere eine Kante ab. Jede Klasse enthält genau eine Realisierung mit x_a = 0 und x_b = 1. Der Repräsentant ist (x − x_a)/(x_b − x_a), erlaubt wegen x_b − x_a ∈ U_S. Er ist eindeutig, denn aus x′ = εx + β und beiden Normierungen folgen β = 0 und ε = 1. Alle Zahlen unten zählen normierte Realisierungen bei fester Knotenbeschriftung.
- **Kantendifferenzen.** Jede Kante wird orientiert, e = (u→v), und d_e := x_v − x_u ∈ U_S gesetzt. Für jeden Kreis C gilt Σ_{e∈C} ±d_e = 0 (*Kreisgleichungen*).
  - Umgekehrt bestimmt jedes d ∈ U_S^E, das alle Kreisgleichungen erfüllt, ein Potential x bis auf Translation. Dieses x ist genau dann eine Realisierung, wenn es injektiv ist.
  - Es gilt x ~ x′ ⟺ d′ = εd für ein ε ∈ U_S. Das ist die S-Äquivalenz von Lösungen des Systems (9) in GHT II.
- **Abgrenzung.** Győry–Hajdu–Tijdeman verlangen zusätzlich x_u − x_v ∉ U_S für Nichtkanten, also G ≅ G_S(A). Diese Variante heißt hier *induziert*.

## 2. Literatur: was ist gelöst?

**Induzierte Variante: Győry–Hajdu–Tijdeman (GHT).**
- Teil I: J. Combin. Theory Ser. A 127 (2014) 314–335, [arXiv:1408.5873](https://arxiv.org/abs/1408.5873).
- Teil II: Acta Math. Hungar. 149 (2016) 423–447, [doi:10.1007/s10474-016-0633-y](https://doi.org/10.1007/s10474-016-0633-y). Den Preprint-Text habe ich lokal geprüft; Satznummern unten nach Teil II.
- Bedingung für Nichtkanten: ausdrücklich ja. Nichtkanten müssen Nicht-S-Einheiten sein.
- Ergebnisse:
  - Thm 4.1: C_{2n} und K₂,₂ sind mit jedem S unendlich darstellbar, C₃, C₅ und K_{m,n} (m > n > 1 oder m = n ≥ 3) mit jedem S nur endlich.
  - Thm 4.3: Ein Graph ist genau dann mit allen K und S darstellbar, wenn er kubisch ist.
  - Thm 5.1 und Kor. 5.1: Ein doppelt zusammenhängender Graph ist genau dann unendlich darstellbar, wenn er eine degenerierte Darstellung hat. Das Kriterium hängt von S ab. Der Beweis verwendet Theorem C: Ein System von S-Einheitengleichungen hat nur endlich viele nichtdegenerierte Äquivalenzklassen; das folgt aus Evertse–Győry, Thm 2.
  - Thm 6.1: Verkleben zweier endlich darstellbarer Graphen längs ≥ 2 Knoten bleibt endlich.
  - Abschnitte 6–7: Dreieckszusammenhängende Graphen und Verallgemeinerungen sind endlich und effektiv.
- Offene Fragen bei GHT: In Teil II fragen sie nach einem Kriterium oder Algorithmus, der für festes K und S die Darstellbarkeit entscheidet. Nach Thm 6.2 schreiben sie sinngemäß, für die Vereinigung zweier unendlich darstellbarer Graphen kennten sie kein einfaches Kriterium.

**Nicht-induzierte Variante (Auftrag).**
- In GHT I/II nicht behandelt. Ćustić–Hajdu–Kreso–Tijdeman ([arXiv:1409.2218](https://arxiv.org/abs/1409.2218)) behandeln Ruzsas Fragen. Dort kommen auch Teilgraphen des S-Einheitengraphen vor, die nicht induziert sind, aber nicht unsere Endlichkeitsfrage.
- Nicht gelesen habe ich Ruzsa (Publ. Math. Debrecen 79 (2011) 675–685), Győrys Graphenarbeiten 1980–2008 und das Buch Evertse–Győry, *Unit Equations in Diophantine Number Theory* (2015). **Neuheit von Satz 1/2 ist deshalb nicht gesichert.** Satz 1 ist das direkte Gegenstück zu GHT Thm 5.1. Den rein kombinatorischen, S-unabhängigen Teil (Satz 2) habe ich nirgends gefunden.

**S-Einheitengleichungen über ℚ** (n Terme, nichtdegeneriert):
- Endlichkeit: van der Poorten–Schlickewei 1982 und Evertse 1984.
- Anzahlschranke: Evertse, Thm 3, zitiert als GHT II Theorem B: N_n ≤ (2³⁵n²)^{n³(|S|+d)}.
- Effektiv für n = 3: Baker sowie Győry–Yu. Das gilt auch mit festen Koeffizienten a·s + b·t = 1.
- Effektiv für n = 4, wenn S höchstens 3 Stellen hat, über ℚ also höchstens 2 Primzahlen: Vojta (Dissertation Harvard 1983, Schubfachargument). Weniger allgemein: Skinner, J. Number Theory 35 (1990).
- Effektiv für n = 5 mit höchstens 3 Stellen: Bajpai–Bennett, Thm 1 ([arXiv:2308.05162](https://arxiv.org/abs/2308.05162)). Die Angabe Acta Arith. 214 (2024) 421–458 stammt aus einem Zitat und ist nicht am Journal geprüft.
- Bajpai–Bennett schreiben sinngemäß, die Fälle n ≥ 4 lägen in fast jeder Situation jenseits der heutigen Technik.
- Vollständige Listen für S = {2,3} bei Bajpai–Bennett:
  - Prop. 5.1: 4 primitive Lösungen für 3 Terme.
  - Prop. 5.2: 62 primitive Lösungen für 4 Terme.
  - Thm 8: 1431 primitive Lösungen für 5 Terme. Die Liste liegt auf der Webseite der Autoren und wurde hier nicht heruntergeladen.

**KI-Repositorien und formal-conjectures:** keine Einträge zu S-Einheiten-Graphen oder Differenzgraphen gefunden. Die Suche war nicht erschöpfend.

- **Nachtrag (Fortsetzung):** In der ersten Fassung fehlten die S-primen Graphen, das Kriterium von Evertse–Győry 1988 und Hellmuth 2013. Siehe Abschnitt 13.

## 3. Kontrollfälle

- **Dreieck.** Die Normierung (0, 1, u) ist genau dann eine Realisierung, wenn u ∈ U_S und 1 − u ∈ U_S, also u + v = 1. Es gibt 3 Lösungen für S={2} (u ∈ {−1, 1/2, 2}) und 21 für S={2,3}. Das stimmt mit Bajpai–Bennett Prop. 5.1 überein (4 primitive Lösungen samt Permutationen und Vorzeichen).
- **Viererzyklus.** Die Folge 0, 1, 1+t, t hat die Differenzen (1, t, −1, −t). Für S={2} und t = 2ⁿ (n ≥ 1) sind die Differenzvektoren paarweise nicht proportional, also gibt es unendlich viele Klassen; geprüft für n = 1..10. Das ist die Familie aus Satz 1 mit y = (0,1,1,0) und z = (0,0,1,1).
- **C₅ trennt die Varianten.** Für S ∋ 2 ist x = (1, 0, τ, 1+τ, 1+2τ) mit τ = 2^k eine nicht-induzierte Realisierung, also gibt es unendlich viele Klassen. Die Sehne v₀v₃ hat die Differenz τ ∈ U_S. Deshalb ist das in der induzierten Variante kein C₅, und dort ist C₅ endlich (GHT II Thm 4.1). Für 2 ∉ S hat jeder ungerade Kreis keine Realisierung: Modulo 2 ist jede S-Einheit eine 2-adische Einheit, und eine ungerade Anzahl davon kann nicht 0 ergeben.

## 4. Das Endlichkeitskriterium

**Definition.** Eine *Turm-Einbettung* von G ist eine injektive Abbildung φ = (y, z): V → ℚ² mit zwei Eigenschaften. Jede Kante ist waagrecht (z gleich, y verschieden; "rot") oder senkrecht (y gleich, z verschieden; "blau"). Beide Sorten kommen vor. Eine *S-Turm-Einbettung* verlangt zusätzlich, dass alle Differenzen längs roter Kanten in y und längs blauer Kanten in z in U_S liegen. G heißt *starr*, wenn es keine Turm-Einbettung gibt.

**Lemma 1 (gleichwertige Fassungen).** Für zusammenhängendes G sind äquivalent:

1. G hat eine Turm-Einbettung.
2. Es gibt eine Rot/Blau-Färbung von E, in der beide Farben vorkommen und keine zwei verschiedenen Knoten zugleich durch einen roten und einen blauen Weg verbunden sind.
3. G ist isomorph zu einem Teilgraphen von K_m □ K_n = L(K_{m,n}), der nicht in einer Zeile oder Spalte liegt.
4. Es gibt Partitionen P, Q von V mit P ≠ {V}, Q ≠ {V} und P ∧ Q diskret, sodass jede Kante in einem Block von P oder von Q liegt.

Ist G zusammenhängend, dann gilt außerdem: G ist starr ⟺ jede injektive Abbildung V → ℚ², bei der alle Kanten waagrecht oder senkrecht sind, legt V auf eine Gerade.

*Beweis.*
- (1⇒2): Färbe waagrechte Kanten rot und senkrechte blau. Ein roter Weg hält z fest, ein blauer y; verbinden beide Wege u und v, folgt φ(u) = φ(v), also u = v.
- (2⇒1): Gib den roten Komponenten paarweise verschiedene ganze Werte für z und den blauen Komponenten verschiedene ganze Werte für y.
  - φ ist injektiv, denn gleiche Komponenten in beiden Farben bedeuten nach 2 denselben Knoten.
  - Die Endpunkte einer roten Kante liegen in verschiedenen blauen Komponenten, denn sonst wären sie rot und blau verbunden. Also unterscheiden sie sich in y; analog für blaue Kanten in z.
- (1⇔3): Die Bilder von y bzw. z sind Spalten- bzw. Zeilenindizes. Ein zusammenhängender Graph, dessen Kanten alle waagrecht sind, liegt in einer Zeile.
- (2⇔4): P sind die roten Komponenten und Q die blauen. Liegen alle Knoten in einer roten Komponente, so verletzt jede blaue Kante Bedingung 2; also P ≠ {V}. Umgekehrt färbe Kanten in P-Blöcken rot und die übrigen blau. Wären alle rot, so wäre P = {V}, weil G zusammenhängend ist.
- Der Zusatz folgt aus 1: Sind alle Kanten von einer Sorte, liegt der zusammenhängende Graph auf einer Geraden. ∎

**Satz 1.** Sei S ≠ ∅ endlich und G zusammenhängend. Dann gilt: R_S(G) ist unendlich ⟺ G hat eine S-Turm-Einbettung.

*Beweis (⇐).* Sei (y, z) eine S-Turm-Einbettung. Für τ ∈ U_S setze x^τ := y + τz.
- Kantenbedingung: Rote Kanten haben die Differenz Δy ∈ U_S, blaue die Differenz τΔz ∈ U_S.
- Injektivität: Für u ≠ v ist (y_u − y_v, z_u − z_v) ≠ (0, 0). Die Gleichung (y_u − y_v) + τ(z_u − z_v) = 0 hat deshalb höchstens eine Lösung τ. Für alle bis auf höchstens |V|(|V|−1)/2 Werte τ ist x^τ eine Realisierung. U_S ist unendlich, da S ≠ ∅.
- Paarweise Inäquivalenz: Aus x^σ ~ x^τ folgt d^σ = εd^τ. Auf einer roten Kante gilt Δy = εΔy, also ε = 1. Auf einer blauen Kante gilt σΔz = τΔz, also σ = τ.

Es gibt also unendlich viele Klassen.

*Beweis (⇒).* Unendlich viele Klassen sind unendlich viele S-Äquivalenzklassen von Lösungen des linearen Systems der Kreisgleichungen in den Unbekannten d_e ∈ U_S. Das ist System (9) von GHT II mit K = ℚ.
1. Nach Theorem C (GHT II, aus Evertse–Győry Thm 2) gibt es nur endlich viele nichtdegenerierte Klassen. Also existiert eine Realisierung x, deren d degeneriert ist.
2. Degeneriert heißt: Es gibt ein I ⊊ E, I ≠ ∅, sodass d·1_I alle Kreisgleichungen erfüllt. Dann erfüllt auch d·1_{E∖I} = d − d·1_I alle Kreisgleichungen.
3. Rot sei E∖I und blau sei I. y sei ein Potential von d·1_{E∖I} und z ein Potential von d·1_I; beide existieren, weil G zusammenhängend ist.
4. Rote Kanten haben Δz = 0 und Δy = d_e ∈ U_S, blaue Kanten Δy = 0 und Δz = d_e ∈ U_S.
5. y + z ist ein Potential von d, also gilt y + z = x + const. Aus (y,z)(u) = (y,z)(v) folgt x_u = x_v, also u = v.
6. Beide Farben kommen vor, weil I echt und nicht leer ist. ∎

**Satz 2.** Für zusammenhängendes G sind äquivalent:
- (a) R_S(G) ist endlich für jede endliche Primzahlmenge S.
- (b) G ist starr.

*Beweis.*
- (b⇒a): Für S = ∅ ist R_∅(G) immer endlich. Normiert sind alle Werte ganz mit |x_v| ≤ |V|. Für S ≠ ∅ liefert eine unendliche Menge R_S(G) nach Satz 1 eine S-Turm-Einbettung, und die ist insbesondere eine Turm-Einbettung.
- (a⇒b), kontrapositiv: Nach dem Beweis (2⇒1) von Lemma 1 hat eine Turm-Einbettung eine Fassung mit ganzzahligen y, z und nichtverschwindenden Kantendifferenzen. Sei S die Menge der Primteiler dieser endlich vielen Differenzen; ist sie leer, setze S = {2}. Dann ist sie eine S-Turm-Einbettung, und R_S(G) ist nach Satz 1 unendlich. ∎

**Quantoren.**
- Satz 1: für alle S ≠ ∅ und alle G.
- Satz 2 (a⇒b): Ist G nicht starr, so gibt es ein S, das von der Einbettung abhängt und mit R_S(G) = ∞ verbunden ist. Für festes S ist "nicht starr" nicht hinreichend für Unendlichkeit. Beispiel: Für S = {3} und ungerade Kreise ist R_S leer.

**Entscheidbarkeit.** Starrheit lässt sich durch Suche über höchstens 2^{|E|−1} Färbungen prüfen (`code/rook.py`).
- Die Kanten eines Dreiecks müssen gleich gefärbt sein, denn ein Dreieck im Gitter liegt auf einer Geraden. Gesucht wird deshalb über Dreiecksklassen.
- Verletzungen von Bedingung 2 sind monoton, sodass Backtracking abschneiden kann.
- Komplexität: nicht untersucht.
- Ob für **festes** S die Existenz einer S-Turm-Einbettung entscheidbar ist, ist nicht geklärt. Das ist das Gegenstück zur Frage von GHT, hier offen.

**Lemma 2 (Bausteine der Starrheit).** Alle Graphen sind zusammenhängend. Die Beweise benutzen den Zusatz zu Lemma 1, also das Bild "alles auf einer Geraden".
- (a) K₂ und K₃ sind starr. Im Dreieck mit u–v waagrecht und v–w senkrecht kann u–w weder waagrecht noch senkrecht sein, ohne zwei Punkte zusammenfallen zu lassen.
- (b) **Verkleben.** Sind G₁, G₂ starr mit |V(G₁) ∩ V(G₂)| ≥ 2, so ist G₁ ∪ G₂ starr. Beide Bildgeraden enthalten zwei verschiedene gemeinsame Punkte und stimmen deshalb überein.
- (c) **Regel G2.** Ist G₁ starr und hat w ∉ V(G₁) mindestens zwei Nachbarn a, b in G₁, dann ist G₁ + w starr. Dabei liegen G₁ auf der Geraden L, a ≠ b auf L.
  - Wären wa und wb beide senkrecht zu L, so wäre φ(a) = φ(b).
  - Ist wa parallel zu L, so liegt w auf L. Dann kann wb nicht senkrecht sein.
- (d) Hat G einen starren, zusammenhängenden, aufspannenden Teilgraphen, so ist G starr. Eine zur Geraden senkrechte Kante würde zwei Punkte identifizieren.
- (e) Hat G eine Brücke und mindestens 2 Kanten, so ist G nicht starr: Lege die beiden Seiten auf zwei Zeilen und setze die Brücke senkrecht. Vgl. GHT II Thm 3.4.
- (f) C_n ist für n ≥ 4 nicht starr: ein Rechteck mit n−2 Punkten auf einer Seite.
- Folgerung: Jeder dreieckszusammenhängende Graph ist starr. Das ist die nicht-induzierte Spiegelung von GHT, Abschnitte 6–7.

**K₂,₃ ist starr.** Seien die Teile {a₁,a₂} und {b₁,b₂,b₃}.
- Ist ein Viererkreis a₁b_ia₂b_j ein echtes Rechteck, so sind a₁ und a₂ Gegenecken. Ein Punkt in Zeile oder Spalte von a₁ *und* in Zeile oder Spalte von a₂ ist dann eine der beiden anderen Ecken. Also fiele b_k auf b_i oder b_j.
- Andernfalls liegen alle drei Viererkreise auf Geraden und damit alles auf einer.

**F₇ ist starr.** F₇ hat graph6 `F?o~_` und die Kanten 04, 14, 25, 35, 45, 06, 16, 26, 36: eine Nabe 6, zwei Viererkreise A = 6-0-4-1 und B = 6-2-5-3 sowie die Brückenkante 4-5.
- Jeder Viererkreis ist kollinear oder ein Rechteck mit 6 als Ecke.
- **A kollinear auf L, B kollinear.** Liegt B auf L, so liegt alles auf L. Steht B senkrecht durch φ(6), so liegen φ(4) ∈ L∖{φ(6)} und φ(5) auf der Senkrechten ohne φ(6). Diese Punkte teilen weder Zeile noch Spalte.
- **A kollinear auf L, B ein Rechteck** (o. B. d. A. L waagrecht; der Fall "B kollinear, A Rechteck" ist symmetrisch). Setze φ(6) = (0,0) und φ(5) = (r,s) mit r, s ≠ 0. φ(4) = (c, 0) muss Zeile oder Spalte mit (r,s) teilen. Daraus folgt c = r, und φ(4) fällt auf die Ecke (r,0) von B.
- **Beide Rechtecke.** φ(4) = (p,q) und φ(5) = (r,s). Aus q = s folgt, dass die Ecken (0,q) und (0,s) zusammenfallen, aus p = r dasselbe für (p,0) und (r,0). Widerspruch zur Injektivität.
- Der Rechner bestätigt das. Die Familie G_m (Nabe, zwei Viererkreise, Weg der Länge m zwischen den Gegenecken) ist starr für m = 0 (das ist K₂,₄) und m = 1 (F₇), aber nicht starr für m ≥ 2, weil der Weg um eine Ecke laufen kann.

## 5. Verschwindende Teilsummen

- **Aufeinanderfolgende Teilsummen.** Verschwindet die Summe der Differenzen auf einem Teilweg eines Kreises, so fallen dessen Endpunkte zusammen. Das ist in einer Realisierung unmöglich.
- **Nicht aufeinanderfolgende Teilsummen** sind erlaubt. Prototyp ist der alternierende Viererkreis (Parallelogramm) mit d₁ + d₃ = 0 und d₂ + d₄ = 0.
- **Ein einzelner degenerierter Kreis erzeugt keinen freien Parameter.** K₄ auf {0,1,2,3} mit S = {2,3} hat sechs Differenzen in U_S. Der Kreis 0-1-3-2-0 hat die Differenzen (1, 2, −1, −2) mit den verschwindenden Teilsummen 1 + (−1) und 2 + (−2). Trotzdem ist K₄ starr und R_S(K₄) endlich.
- Entscheidend ist eine **gemeinsame** Teilmenge I ⊂ E, die in *allen* Kreisen gleichzeitig verschwindet (Satz 1). Bei überlappenden Kreisen ist das die eigentliche Bedingung.
- **Minimales Beispiel.** In K₂,₃ kann jeder der drei Viererkreise einzeln alternieren, aber höchstens einer zugleich (Beweis von Satz 4). Das verhindert den freien Parameter, den C₄ allein hat.

## 6. Effektivität: Struktur

**Lemma 3 (Lückenlemma, S = {p}).** Sei Σ_{i=1}^k ε_i p^{a_i} = 0 nichtdegeneriert mit ε_i = ±1 und a₁ ≤ … ≤ a_k. Dann gilt a_{j+1} − a_j ≤ ⌊log_p j⌋ für alle j. Insbesondere ist a_k − a₁ ≤ M_k := Σ_{j<k} ⌊log_p j⌋.

*Beweis.* Setze s_j := Σ_{i≤j} ε_i p^{a_i}.
- s_j ≠ 0 wegen Nichtdegeneriertheit.
- s_j = −Σ_{i>j} ε_i p^{a_i}, also ist s_j durch p^{a_{j+1}} teilbar (nach Skalierung ganzzahlig).
- |s_j| ≤ j·p^{a_j}.
- Zusammen folgt p^{a_{j+1}} ≤ j·p^{a_j}. ∎

Werte von M_k: für p = 2 ist M₃ = 1, M₄ = 2, M₅ = 4, M₈ = 10; für p = 3 ist M₄ = 1, M₅ = 2; für p ≥ 5 ist M₄ = M₅ = 0. Für kleine Fälle ist das per Brute Force geprüft (`logs/sunits.log`).

**Lemma 4 (Blockketten-Lemma).** Sei G starr und x eine Realisierung.
- Zerlege für jeden Kreis C die Summe Σ ±d_e in minimale verschwindende Teilsummen ("Blöcke").
- Der Hypergraph auf E, dessen Hyperkanten alle Blöcke aller Kreise sind, ist zusammenhängend. Für G = K₂ ist das trivial.

*Beweis.*
- Nach Lemma 2(e) hat G keine Brücke, also liegt jede Kante auf einem Kreis.
- Angenommen, I ist eine Zusammenhangskomponente mit I ≠ E. Dann ist C ∩ I für jeden Kreis eine Vereinigung von Blöcken, also ist Σ_{e∈C∩I} ±d_e = 0.
- Der Beweis (⇒) von Satz 1 liefert dann eine S-Turm-Einbettung, im Widerspruch zur Starrheit. ∎

**Folgerung (Reduktion).** Sei G starr mit Umfang c. Für 3 ≤ k ≤ c gelte: Jede nichtdegenerierte Lösung von u₁+…+u_k = 0 in U_S erfüllt h(u_i/u_j) ≤ B_k. Dann gilt für jede normierte Realisierung h(d_e) ≤ (|E|−1)·max_k B_k (Kette von höchstens |E|−1 Blöcken; 2-Blöcke haben Quotient −1). R_S(G) ist damit effektiv aufzählbar.
- Für S = {p}: |v_p(d_e)| ≤ (|E|−1)·M_c. **Jeder starre Graph ist für |S| = 1 effektiv**, und für kleine Graphen ist die Aufzählung praktisch ausführbar.
- Die Regeln aus Lemma 2 übertragen sich arithmetisch.
  - Verkleben längs zweier Knoten u, v: Die Normierung durch (x_u, x_v) kombiniert endliche Listen.
  - Regel G2 führt auf s − t = x_b − x_a, also eine 3-Term-Gleichung mit festen Koeffizienten. Die ist nach Baker bzw. Győry–Yu effektiv.
  - Graphen in der Hülle von Dreiecken, Verkleben und G2 brauchen deshalb nur 3-Term-Gleichungen, unabhängig vom Umfang.

## 7. Das erste echte Hindernis und Alpöges FourTermEquation

**Satz 4 (K₂,₃ ⟺ 4-Term-Gleichung).** Seien S endlich und B, H ≥ 0. Normiert wird an der Kante a₁b₁.
- (i) Erfüllt jede nichtdegenerierte Lösung von u₁+u₂+u₃+u₄ = 0 in U_S die Schranke max h(u_i/u_j) ≤ B, so gilt für jede normierte Realisierung von K₂,₃ h(d_e) ≤ B.
- (ii) Gilt h(d_e) ≤ H für alle normierten Realisierungen, so erfüllt jede nichtdegenerierte 4-Term-Lösung h(u_i/u_j) ≤ 2H.

Effektive Höhenschranken für die beiden Probleme sind also äquivalent.

*Beweis.* Setze x_{a₁} = 0, x_{a₂} = w und b_i := x_{b_i}. Der Kreis a₁b_ia₂b_j hat die Differenzen (b_i, w−b_i, b_j−w, −b_j).
- Aufeinanderfolgende Paare verschwinden nicht (Abschnitt 5), Einzel- und Dreiersummen ebenfalls nicht. Jeder Kreis ist deshalb **nichtdegeneriert oder alternierend**; alternierend heißt b_i + b_j = w.
- Zwei alternierende Kreise teilen einen Index, sodass zwei b zusammenfielen. Also ist höchstens einer alternierend.
- (i): Unter den Kreisen durch a₁b₁, nämlich {1,2} und {1,3}, ist mindestens einer nichtdegeneriert, etwa {1,2}. Seine vier Differenzen haben Höhe ≤ B relativ zu d = 1.
  - Ist auch {1,3} nichtdegeneriert, folgt dasselbe für b₃.
  - Sonst ist b₃ = w − 1 eine bereits beschränkte Differenz, und b₃ − w = −1.
- (ii): Sei (u₁..u₄) nichtdegeneriert. Setze x_{a₁} = 0, x_{b₁} = u₁, x_{a₂} = u₁+u₂ und x_{b₂} = −u₄.
  - Verschiedenheit: u₁+u₂ ≠ 0 und u₂+u₃ ≠ 0.
  - Für b₃ wähle u₂ (zulässig, falls u₁ ≠ u₂) oder −u₃ (zulässig, falls u₃ ≠ u₄). Beide Wahlen ergeben S-Einheiten-Kanten, und die übrigen Verschiedenheiten folgen aus der Nichtdegeneriertheit.
  - Wäre u₁ = u₂ und u₃ = u₄, so wäre u₁ + u₃ = 0 degeneriert.
  - Normiert durch u₁ wird h(u_i/u₁) ≤ H, also h(u_i/u_j) ≤ 2H. ∎

**K₂,₃ ist das kleinste Gegenbeispiel** zu "endlich für alle S ⟺ dreieckszusammenhängend", unter Graphen mit mindestens 2 Kanten. Auf ≤ 4 Knoten sind alle starren Graphen mit ≥ 2 Kanten dreieckszusammenhängend (K₃, Raute, K₄). Auf 5 Knoten sind genau 2 der 8 starren Graphen nicht dreieckszusammenhängend, und beide enthalten K₂,₃ aufspannend. Hier verhindern drei überlappende Viererkreise den freien Parameter.

**Satz 5 (F₇ ⟺ 5-Term-Gleichung; die Ausnahme betrifft nur alternierende Vierecke).** Betrachte F₇-Realisierungen, bei denen beide Viererkreise alternieren. Mit x₆ = 0 gilt dann x₀ = s₀, x₁ = t₀, x₄ = s₀+t₀, x₂ = s₂, x₃ = t₂ und x₅ = s₂+t₂. Die Kante 4-5 liefert s₀ + t₀ + u − t₂ − s₂ = 0 mit u = x₅ − x₄.
- Jede solche Realisierung ergibt eine **nichtdegenerierte** 5-Term-Lösung. Jede verschwindende Zweiersumme ließe zwei der sieben Werte zusammenfallen; alle zehn Fälle sind geprüft.
- Umgekehrt entsteht jede nichtdegenerierte Klasse so, bei passender Rollenverteilung, mit **genau einer Ausnahme**: der Klasse von (1,1,1,1,−4), die nur für 2 ∈ S existiert. Die einzigen Verschiedenheitsbedingungen, die nicht aus der Nichtdegeneriertheit folgen, sind s₀ ≠ t₀ und s₂ ≠ t₂. Sie lassen sich genau dann nicht erfüllen, wenn vier der fünf Werte gleich sind.
- Effektive Aufzählung von R_S(F₇) liefert deshalb effektive 5-Term-Schranken. Umgekehrt genügen effektive 3-, 4- und 5-Term-Schranken (Folgerung in Abschnitt 6, Umfang 5).
- **Nachtrag 2026-12-10.** Die Ausnahme gilt nur für die alternierende Konstruktion. F₇ = A₄ trägt (1,1,1,1,−4) mit nicht alternierendem linkem Viereck: (a; x₁, …, x₄; y₂, y₃) = (0; −2, 1, 4, −1; 2, 3) ist eine S={2}-Realisierung, deren Fünferkreis Z(2,3) die Terme (1,1,1,1,−4) trägt (`code/a5_encoding_check2.py`). F₇ kodiert also jede Klasse.
- **Rechnercheck der Konstruktionen** (`code/check_constructions.py`, vollständig nach Lemma 3):
  - S={2}: Alle 12 geordneten nichtdegenerierten 4-Term-Lösungen (u₁ = 1) erscheinen als Kreis a₁b₁a₂b₂ einer K₂,₃-Realisierung. Von den 65 geordneten 5-Term-Lösungen werden alle bis auf genau die 5 Anordnungen der Klasse (1,1,1,1,−4) von der alternierenden F₇-Konstruktion realisiert.
  - S={3}: 4 von 4 Lösungen mit 4 Termen; es gibt 0 Lösungen mit 5 Termen (Parität).

**Alpöges angekündigte Aussage.**
- Quelle: Alpöges Paket `statements_12_07`, Datei `Statements/FourTermEquation.lean`, Commit cf33598 (für Experiment 008 lokal gebaut). Dort steht `theorem statement : Statement := sorry`; die Aussage ist also **angekündigt, nicht bewiesen**.
- Inhalt (`OffLines`):
  - Voraussetzungen: ein Zahlkörper F, N ≥ 7 mit N ≠ 8 sowie c, x ∈ F⁴ mit c_i ≠ 0, Σ c_i x_i^N = 0 und c_i x_i^N + c_j x_j^N ≠ 0 für alle i ≠ j.
  - Schluss: N·logHeight(x) ≤ logHeight(c⁻¹) + ack(13,28)·count + ack(13, [F:ℚ]+29)·(1 + log|disc F|).
  - Dabei ist count = Σ log N(v) über die endlichen Stellen v, an denen ein c_i keine Einheit ist. logHeight ist die projektive Höhe aus Mathlib (`mulHeight_smul_eq_mulHeight`), und c⁻¹ wird komponentenweise gebildet.
  - Bei vier Termen ist "keine verschwindende Zweiersumme" dasselbe wie nichtdegeneriert.
- **Anwendung über ℚ mit N = 7.** Schreibe u_i = c_i·x_i⁷ mit c_i = ±∏_{p∈S} p^{r_{i,p}}, 0 ≤ r ≤ 6; das Vorzeichen geht in c_i ein. Sei P := ∏_{p∈S} p. Dann gelten:
  - h(c⁻¹), h(c) ≤ 6 log P und count ≤ log P;
  - [ℚ:ℚ] = 1 und disc = 1;
  - h(u) ≤ h(c) + 7h(x), da die projektive Höhe unter komponentenweisem Produkt submultiplikativ ist und h(x⁷) = 7h(x).

  Zusammen ergibt sich für jede nichtdegenerierte Lösung von u₁+u₂+u₃+u₄ = 0 in U_S, *falls die angekündigte Aussage stimmt*:

  **h(u_i/u_j) ≤ h(u) ≤ (12 + ack(13,28))·Σ_{p∈S} log p + ack(13,30).**

  Das ist eine explizite Schranke für |v_p(u_i/u_j)| und damit eine effektive, aber nicht praktische Aufzählung.
- **Genauer Zusatzschluss.** Für **jedes** endliche S, auch |S| ≥ 3, ist R_S(G) für jeden starren Graphen mit Umfang ≤ 4 effektiv aufzählbar. Grund: Lemma 4 und die Folgerung aus Abschnitt 6, mit Baker für 3 Terme. Beispiele sind K₂,₃ und K₂,ₙ. Für K₂,₃ ist das nach Satz 4 sogar äquivalent zur 4-Term-Aussage für dieses S.
- **Vergleich mit dem stärksten unbedingten Resultat.** Ohne die Aussage ist effektiv bekannt: 4 Terme mit |S| ≤ 2 (Vojta 1983) und 5 Terme mit |S| ≤ 2 (Bajpai–Bennett Thm 1). Für |S| ≤ 2 bringt `FourTermEquation` also nur eine andere, viel schlechtere explizite Schranke. Neu ist allein der Fall |S| ≥ 3 bei 4 Termen.
- **Was die Aussage nicht leistet.** F₇ für |S| ≥ 3 braucht nach Satz 5 die 5-Term-Gleichung. Die Rückführung von 5 auf 4 Terme ("matching") bei Bajpai–Bennett nutzt |S| ≤ 3 Stellen. Ebenso bleiben alle starren Graphen offen, deren Zertifikat mehr als 4 Terme braucht.
- **Hinweis, nicht geprüft.** `EffectiveSubspace.lean` im selben Paket kündigt einen Teilraumsatz mit einer Hyperebene beschränkter Höhe an. Damit wären plausibel alle n-Term-Gleichungen effektiv. Die Rückführung habe ich nicht verifiziert, deshalb benutze ich die Aussage nicht.

## 8. Effektivitätstabelle (über ℚ; |S| = Anzahl der Primzahlen)

| Klasse | Gleichungen | \|S\| = 1 | \|S\| = 2 | \|S\| ≥ 3 |
|---|---|---|---|---|
| Hülle aus Δ, Verkleben, G2 | 3 Terme (mit Koeffizienten) | eff., prakt. | eff. (Baker, Győry–Yu); S={2,3}: 21 Dreieckslösungen | eff.; prakt. für kleine S nach Standardverfahren (hier nicht ausgeführt) |
| K₂,₃; allgemein Umfang ≤ 4 | ≤ 4 Terme | eff., prakt. (Lemma 3): K₂,₃ hat 30 Realisierungen für {2}, 6 für {3}, 0 für p ≥ 5 | eff. (Vojta); S={2,3}: K₂,₃ hat 18108 Realisierungen, vollständig gestützt auf BB Prop. 5.1/5.2 | **endlich, effektiv offen**; effektiv nur mit `FourTermEquation` (Ackermann) |
| F₇; allgemein Umfang ≤ 5 | ≤ 5 Terme | eff., prakt.: F₇ hat 236 für {2}, 0 für ungerades p | eff. (BB Thm 1); S={2,3} prakt. machbar mit der Liste aus BB Thm 8, nicht ausgeführt | **endlich, effektiv offen**, auch mit `FourTermEquation` |
| starr, Umfang c ≥ 6 | ≤ c Terme | eff. (\|v_p\| ≤ (\|E\|−1)·M_c) | endlich; effektive Aussage mir nicht bekannt (nicht systematisch geprüft) | endlich |
| Stufe k (Abschnitt 12); bis 9 Knoten k ≤ 5 | Schritte mit ≤ k Termen, feste Koeffizienten | eff. | eff. für k ≤ 5 (Vojta, BB Thm 1), also alle starren Graphen bis 9 Knoten | eff. für k ≤ 3; k = 4 nur mit `FourTermEquation`; k = 5 offen |

## 9. Rechnerische Klassifikation (zusammenhängende Graphen, `geng -c`)

| n | zush. | starr | dreieckszush. | H-zush. (GHT II §6) | Hülle Δ+G2 | + K₂,₃-Stücke | + F₇-Stücke | unerklärt |
|---|---|---|---|---|---|---|---|---|
| 5 | 21 | 8 | 6 | 6 | 7 | 8 | 8 | 0 |
| 6 | 112 | 44 | 27 | 30 | 40 | 44 | 44 | 0 |
| 7 | 853 | 392 | 187 | 228 | 366 | 387 | 392 | 0 |
| 8 | 11117 | 6309 | 2365 | 3418 | 6045 | 6246 | 6304 | **5** |

- "Hülle" bedeutet: Ausgehend von Dreiecksklassen und Einzelkanten wird verklebt (≥ 2 gemeinsame Knoten) und Regel G2 angewandt, bis ein Stück alle Knoten und Kanten enthält. Das ist ein Zertifikat für Starrheit samt Termzahl.
- Konsistenzprüfungen ergaben keine Widersprüche: Jeder durch die Hülle erklärte und jeder H-zusammenhängende Graph ist laut Suche starr.
- **Kantenminimal starre Graphen** (Anzahl je n):

  | n | Anzahl | Bemerkung |
  |---|---|---|
  | 2 | 1 | |
  | 3 | 1 | |
  | 4 | 1 | |
  | 5 | 2 | K₂,₃ mit 6 Kanten, Fächer mit 7 |
  | 6 | 7 | |
  | 7 | 24 | F₇ ist der einzige mit 9 Kanten |
  | 8 | 133 | 74 mit K₂,₃, 59 ohne |

- **Fünf in der ersten Fassung unerklärte starre Graphen auf 8 Knoten:** `G?qreW` und ``GCR`sw`` mit 12 Kanten, `GCpdjo`, `GCZJdg` und `GCXmdo` mit 13 Kanten. Diese Liste ist **aufgelöst in Abschnitt 12**: Die Graphen haben Stufe 4, 4, 4, 4, 3. Die Hüllenregeln waren nur zu eng.

## 10. Offene Enden (nach Priorität, Stand Fortsetzung)

1. **Gibt es starre Graphen mit Stufe ≥ 6?** Ja, mit 11 Knoten (Abschnitt 12.7). Bis 9 Knoten nicht.
   - Offen: der kleinste Fall mit Dreiecken bei 10 Knoten.
   - Offen: ein Zeuge für ``J?AA@r_u?N?``. Er kodiert eine allgemeine 6-Term-Gleichung.
   - Offen: Stufe 7. Unter den dreiecksfreien, zweifach zusammenhängenden Graphen mit 12 Knoten gibt es keine (Abschnitt 12.7). Graphen mit Dreiecken ab 10 Knoten und alle Graphen ab 13 Knoten sind ungeprüft.
   - Wenn die Bauregeln aus Punkt 3 die Stufe nicht erhöhen, genügt die Suche unter basischen S-primen Graphen.
   - Bei 10 Knoten gibt es 11716571 zusammenhängende Graphen. Ein voller Lauf braucht Vorfilter und viele Stunden.
2. **Untere Schranken.**
   - Für `GCpdjo` und `GCZJdg` ist keine Kodierung der 4-Term-Gleichung bekannt.
   - Für A₅ bewiesen (NOTE_An.md, Satz B); für ``H?B@`zI`` gibt es nur die Probe.
   - Für ``H?`FBqs`` und ``H?ABvI[`` fehlt auch die Probe.
3. **Bauregeln von Lamprey–Barnes 1995** (Congr. Numer. 109) mit den Verklebungsregeln aus Abschnitt 4 und 12 vergleichen.
   - Nach KLP entsteht jeder S-prime Graph aus basischen durch zwei Regeln.
   - Erhöhen diese Regeln die Stufe nicht über 3, so wäre die Stufe eines Graphen höchstens das Maximum aus 3 und den Stufen seiner basischen Bausteine.
   - Der Text liegt nicht vor.
4. F₇ mit S={2,3} vollständig aus der Liste von Bajpai–Bennett Thm 8 aufzählen. Das braucht einen Download, also vorher Rückfrage.
5. Neuheit der Stufen gezielt prüfen. Kandidaten sind Győry–Yu 2006 (Acta Arith. 123), Győry, arXiv:1901.11289, und Kapitel 9–10 von Evertse–Győry 2015.
6. GHT II Thm 4.1(ii): den Beweis in der Journalfassung prüfen (Abschnitt 13).
7. Induzierte Variante: Satz 1/2 übertragen sich nicht direkt, weil Bedingung 2(d) dort nicht monoton ist.

## 11. Reproduktion (lokal, Python 3, nauty `geng`)

Aus dem Experimentordner:

```bash
(for n in 2 3 4 5 6 7; do geng -cq $n; done) | python3 -B code/rook.py --minimal > logs/classify_n2-7.log 2>&1
```
```bash
geng -cq 8 | python3 -B code/rook.py --minimal > logs/classify_n8.log 2>&1
```
```bash
cat logs/classify_n2-7.log logs/classify_n8.log | $VENV -B code/f7_closure.py | tee logs/f7_closure.log
```
```bash
python3 -B code/sunits.py > logs/sunits.log 2>&1
```
```bash
python3 -B code/k23_s23.py | tee logs/k23_s23.log
```
```bash
python3 -B code/k23_literature_check.py | tee logs/k23_literature_check.log
```
```bash
python3 -B code/check_constructions.py | tee logs/check_constructions.log
```

Laufzeiten: jeweils Sekunden; `sunits.py` etwa 13 s. `f7_closure.py` braucht networkx, daher das venv. Textauszüge fremder Arbeiten liegen nur lokal unter `lit/` und werden nicht veröffentlicht.

Fortsetzung (Stufen, Proben; `$VENV` = ein Python 3 mit networkx):

```bash
printf '%s\n' 'G?qreW' 'GCR`sw' 'GCpdjo' 'GCZJdg' 'GCXmdo' | python3 -B code/level_prover.py 6 | tee logs/level_rest5.log
```
```bash
for n in 2 3 4 5 6 7 8; do geng -cq $n | python3 -B code/level_all.py 6 > logs/level_n$n.log 2>&1; done
```
```bash
geng -cq 8 | python3 -B code/level_fast.py 7 > logs/level_fast_n8.log 2>&1
```
```bash
geng -cq 9 | python3 -B code/level_fast.py 7 > logs/level_fast_n9.log 2>&1
```
```bash
cat logs/level_n7.log logs/level_fast_n8.log logs/level_fast_n9.log | $VENV -B code/level5_structure.py | tee logs/level5_structure.log
```
```bash
$VENV -B code/level5_noF7.py | tee logs/level5_noF7.log
```
```bash
cat logs/level_n[2-8].log logs/level_fast_n9.log | $VENV -B code/basic_sprime.py | tee logs/basic_sprime.log
```
```bash
python3 -B code/an_family.py 7 | tee logs/an_family.log
```
```bash
python3 -B code/replay_check.py 2 5 'DFw' 'F?o~_' 'G?qreW' 'GCR`sw' 'GCpdjo' 'GCZJdg' 'GCXmdo' 'G?Bepw' 'G?bF`w' 'G?`cno' 'G?`c~_' 'G?q`v_' | tee logs/replay_S2.log
```
```bash
python3 -B code/replay_check.py 2,3 2 'DFw' 'F?o~_' > logs/replay_S23.log 2>&1
```
```bash
python3 -B code/replay_check.py 2,3 1 'G?qreW' 'GCR`sw' 'GCpdjo' | sed 's/ edges \[[^]]*\]//' | tee logs/replay_S23_box1.log
```
```bash
python3 -B code/encode4_check.py | tee logs/encode4_check.log
```
```bash
python3 -B code/encode5_check2.py 2 | tee logs/encode5_check2.log
```
```bash
$VENV -B code/encode5_check.py 6 'F?o~_' 'H?AFCp{' 'H?B@`zI' 'H?ABvI[' 'H?`FBqs' | tee logs/encode5_check.log
```
```bash
$VENV -B code/restgraphs_structure.py | tee logs/restgraphs_structure.log
```
```bash
python3 -B code/realisation_levels.py 5 'DFw' 'F?o~_' 'G?qreW' 'GCR`sw' 'GCpdjo' 'GCZJdg' 'GCXmdo' | tee logs/realisation_levels_S2.log
```

Fortsetzung 2 und A_n (`$VENV` = Python mit networkx, siehe oben). Die Befehle stehen so da, wie sie in der Sitzung liefen, mit `$VENV` statt des lokalen Pfads. Zeitgrenzen (`timeout`) sind dort angegeben, wo eine die Ausgabe abschneidet (dritter Lauf von `t3_system.py`, zweiter Lauf von `lemma4b_check.py`) oder abschneiden könnte.

Suchen mit 9 und 10 Knoten, Liste der basischen Graphen mit 10 Knoten:
```bash
geng -Ctq 9 | $VENV -B code/basic_search.py 7 > logs/basic_search_n9.log 2>&1
```
```bash
geng -Ctq 10 | $VENV -B code/basic_search.py 7 > logs/basic_search_n10.log 2>&1; awk '$1=="R" && $5==1{print $2, $6}' logs/basic_search_n10.log > logs/basic_n10.txt
```
11 Knoten in 14 Teilen, Zusammenführen, abgeleitete Listen:
```bash
mkdir -p logs/n11parts; for i in $(seq 0 13); do (geng -Ctq 11 $i/14 | $VENV -B code/basic_search.py 7 logs/basic_n10.txt > logs/n11parts/part$i.log 2>&1) & done; wait; cat logs/n11parts/part*.log | grep -v summary > logs/basic_search_n11.log; grep -h summary logs/n11parts/part*.log | cut -c1-300 > logs/basic_search_n11_summaries.log
```
```bash
awk '$1=="R" && $6=="6"' logs/basic_search_n11.log > logs/level6_n11.txt; awk '$1=="R" && $5==1{print $2, $6}' logs/basic_search_n11.log > logs/basic_n11.txt; cat logs/basic_n10.txt logs/basic_n11.txt > logs/basic_n10_11.txt
```
12 Knoten in 12 Teilen (etwa 2,8 Stunden; die gemessenen Zeiten je Teil, Wanduhr, ergeben zusammen 23,5 Stunden):
```bash
mkdir -p logs/n12parts; for i in $(seq 0 11); do (geng -Ctq 12 $i/12 | nice -n 10 $VENV -B code/basic_search.py 7 logs/basic_n10_11.txt > logs/n12parts/part$i.log 2>&1) & done; wait; cat logs/n12parts/part*.log | grep -v summary > logs/basic_search_n12.log; grep -h summary logs/n12parts/part*.log > logs/basic_search_n12_summaries.log
```
- Im Repository liegt `logs/basic_search_n12.log` gzip-komprimiert als `logs/basic_search_n12.log.gz`. Die Teil-Logs (`logs/n11parts/`, `logs/n12parts/`) sind nicht veröffentlicht.
- `grep` war in der Sitzung eine Shell-Funktion auf Basis von ripgrep, die mehrere Dateien parallel durchsucht. Die Zeilen der beiden `*_summaries.log` stehen daher in zufälliger Reihenfolge. Ein gewöhnliches `grep` liefert dieselben Zeilen in fester Reihenfolge.
- Die Läufe mit 9, 10 und 11 Knoten liefen mit einer früheren Fassung von `code/basic_search.py`. Sie las aus der Datei `argv[2]` nur die graph6-Spalte; `logs/basic_n10.txt` hatte damals nur diese Spalte. Die veröffentlichte Fassung liest Zeilen `<g6> <Stufe>` und zählt für "Z5" nur Bausteine mit Stufe ≤ 5. Für n ≤ 11 ändert das nichts, weil alle basischen Graphen mit höchstens 10 Knoten Stufe ≤ 5 haben.

Stufe 6 und A_n:
```bash
timeout 900 python3 -B code/replay_check.py 2 4 'J???FAW`b{?' 'J??E@_KBv`?' 'J?AA@r_u?N?' 'J?AEB?WwG}?' 'J?BDB?WwG}?' 2>&1 | sed 's/ edges \[[^]]*\]//' | tee logs/replay_level6_S2.log
```
```bash
python3 -B code/exact_level_validate.py 3 2>&1 | tee logs/exact_level_validate.log; python3 -B code/level6_lower.py 2>&1 | tee logs/level6_lower.log; python3 -B code/an_lower.py 3 4 5 6 7 2>&1 | tee logs/an_lower.log
```
```bash
python3 -B code/basis_bound.py logs/level_fast_n8.log logs/level_fast_n9.log 2>&1 | tee logs/basis_bound.log; python3 -B code/an_compare.py 7 2>&1 | tee logs/an_compare.log
```
```bash
(timeout 600 python3 -B code/lemma4b_check.py 2 4 3 4 5 6; timeout 600 python3 -B code/lemma4b_check.py 2,3 1 3 4 5) 2>&1 | tee logs/lemma4b_check.log
```
T3 und W (Abschnitt 12.7):
```bash
python3 -B code/t3_lower.py 2 4 2>&1 | tee logs/t3_lower_S2.log; python3 -B code/t3_example.py | tee logs/t3_example.log
```
```bash
(timeout 500 python3 -B code/t3_system.py 2,3 box 2; timeout 500 python3 -B code/t3_system.py 2,3,5 box 1; timeout 500 python3 -B code/t3_system.py 2,3,5,7 int 64) 2>&1 | tee logs/t3_system.log
```
```bash
python3 -B code/w_lower.py 3 2>&1 | tee logs/w_lower.log
```

Nachgerechnet am 2026-12-10 zwischen 15:12 und 15:25 CET mit dem veröffentlichten Code, in einer frischen Kopie des Experimentordners: alle Befehle dieses Blocks außer der Suche mit 12 Knoten. Alle Logs entstehen wieder gleich, abgesehen von den Laufzeiten in den Zusammenfassungszeilen und der Zeilenreihenfolge von `logs/basic_search_n11_summaries.log`. Der dritte Lauf von `t3_system.py` (S={2,3,5,7}) endet an seiner Zeitgrenze ohne Ausgabe, der zweite Lauf von `lemma4b_check.py` (S={2,3}) bei A₅ (NOTE_An.md §8). Beides war schon im ursprünglichen Lauf so.

## 12. Fortsetzung (2026-12-10, ab 01:03 CET): Stufen und die fünf Restgraphen

Anlass: Auf Wunsch des Nutzers wurden die fünf Restgraphen aus Abschnitt 9 untersucht. Ein externes Feedback hatte gefragt, ob sie neue 6-Term-Bausteine sind, und Neuheit als Priorität 1 genannt (Abschnitt 13).

**Antwort: nein.** Die fünf Graphen haben die Stufen 4, 4, 4, 4 und 3. Bis 8 Knoten braucht überhaupt kein starrer Graph mehr als 5 Terme.

### 12.1 Stufe einer Herleitung

- **Rahmen.** Fixiere eine Realisierung x und die normierte Kante e₀. Ein *Rahmen* ist eine Kantenmenge, deren Verhältnisse d_e/d_f schon bis auf endlich viele Möglichkeiten bestimmt sind. Der Rahmen von e₀ heißt *bekannt*. Anfangs ist jede Kante ein eigener Rahmen.
- **Schritt.** Wähle einen einfachen Kreis C und fasse seine Gleichung nach Rahmen zusammen: Σ_F c_F λ_F = 0. Dabei ist λ_F ∈ U_S der Maßstab des Rahmens, und c_F ist durch die bekannten Verhältnisse festgelegt.
  - Eine minimale verschwindende Gruppe G von Termen ist eine nichtdegenerierte S-Einheitengleichung mit |G| Termen und festen Koeffizienten.
  - Sie bestimmt die Verhältnisse der λ_F (F ∈ G) bis auf endlich viele Möglichkeiten. Die Rahmen in G werden vereinigt. **Schrittgröße** ist |G|.
- **Abschluss.** Folgt aus bereits benutzten verschwindenden Gruppen linear, dass d_e ein festes Vielfaches einer Kombination der Kanten eines Rahmens ist, dann tritt e diesem Rahmen bei.
- **Stufe.** Die Stufe von x ist die kleinste mögliche größte Schrittgröße einer Herleitung, die mit allen Kanten im bekannten Rahmen endet. Die Stufe des Graphen ist das Maximum über alle S und alle x.
  - Das Blockketten-Lemma (Lemma 4) ist der Spezialfall mit einelementigen Rahmen. Es liefert Stufe ≤ Umfang.
- **Bedeutung.** Gilt Stufe(G) ≤ k und gibt es effektive Höhenschranken für nichtdegenerierte Lösungen von a₁u₁+…+a_mu_m = 0 (feste a_i ∈ ℚ*, u_i ∈ U_S) für alle m ≤ k, so ist R_S(G) effektiv aufzählbar. Solche Schranken sind bekannt:
  - m = 3 für jedes S (Baker, Győry–Yu);
  - m = 4 und m = 5 für höchstens zwei Primzahlen (Vojta 1983; Bajpai–Bennett Thm 1). Beide Resultate erlauben feste Koeffizienten, siehe Bajpai–Bennett, Gleichung (1);
  - bedingt m = 4 für jedes S mit `FourTermEquation`. Die Aussage erlaubt beliebige Koeffizienten c_i, und deren Höhe und Primteiler gehen in die Schranke ein.

### 12.2 Der Beweiser (`code/level_prover.py`)

Der Beweiser ist eine UND-ODER-Suche über abstrakte Zustände (Rahmen, W).
- W ⊂ ℚ^V mit x₀ = 0 ist der Unterraum, den die bisher benutzten verschwindenden Teilsummen ausschneiden.
- Zug des Beweisers: ein einfacher Kreis C und ein Pivot-Rahmen F₀. Es zählen nur Kreise mit höchstens k von null verschiedenen Rahmentermen auf W.
- Antwort des Gegners: eine Gruppe G ∋ F₀. |G| = 1 bedeutet c_{F₀} = 0. Die lineare Bedingung "Summe über G = 0" kommt zu W hinzu.
- Ein Zweig ist geschlossen, wenn alle Kanten im bekannten Rahmen liegen oder wenn W ein x_u = x_v mit u ≠ v erzwingt (dann gibt es keine Realisierung).

*Korrektheit.* Jede Realisierung, für jedes S, folgt an jedem Knoten dem Zweig ihrer wahren minimalen verschwindenden Gruppe durch F₀. Dort ist der Schritt eine nichtdegenerierte Gleichung. Jeder Zweig vereinigt Rahmen oder verkleinert W echt, weil Kreise mit mehr als k Rahmentermen nie benutzt werden; die Suche terminiert also. Alle Schlüsse sind lineare Algebra über ℚ und gelten für alle S gleichzeitig. Der Beweiser liefert **obere Schranken**; er benutzt nur Kreisgleichungen.

*Tests.*

| Graph | Stufe |
|---|---|
| K₃, Raute, K₄ | 3 |
| K₂,₃, K₂,₄ | 4 |
| F₇ | 5 |
| C₄ | nicht starr |

Das passt zu Satz 4 und Satz 5. Stufe 3 für K₂,₃ würde dagegen die 4-Term-Gleichung auf Baker zurückführen.

*Gegenprobe der Korrektheit* (`code/replay_check.py`). Der Beweiser zeichnet seine Gewinnstrategie auf, also Kreis und Pivot an jedem Zustand. Die Strategie wird an tatsächlichen Realisierungen nachgespielt; den Zweig wählt die wahre minimale verschwindende Gruppe durch den Pivot. Geprüft wird an jedem Schritt:
- alle Bedingungen in W gelten für x;
- kein echtes x betritt einen Kollisionszweig;
- jeder Schritt ist nichtdegeneriert und hat höchstens k Terme;
- jeder Pfad endet mit allen Kanten im bekannten Rahmen.

| Graphen | S, Kasten | Realisierungen | Befund |
|---|---|---|---|
| K₂,₃, F₇, die fünf Restgraphen und die fünf Graphen mit Stufe 5 auf 8 Knoten | {2}, \|e\| ≤ 5 | 2717 | keiner |
| K₂,₃, F₇ | {2,3}, Exponenten ≤ 2 | 1214882 | keiner |
| `G?qreW`, ``GCR`sw``, `GCpdjo` | {2,3}, Exponenten ≤ 1 | 573761 | keiner; die übrigen vier Graphen wegen der Zeitgrenze nur mit S={2} |

Für K₂,₃ (30) und F₇ (236) ist der Kasten mit S={2} nach Lemma 3/4 vollständig.

*Keine untere Schranke.* `code/realisation_levels.py` berechnet für jede Realisierung eine gierige Herleitung. Sie ist nur eine obere Schranke für die Stufe dieser Realisierung, denn Verschmelzen kann kleine verschwindende Gruppen verdecken. Untere Schranken für die Schwierigkeit liefern nur Kodierungen (12.4, 12.6, NOTE_An.md Satz B); untere Schranken für die Stufe dieser Methode liefert die exakte Suche über alle Herleitungen (`code/exact_level.py`, 12.7).

### 12.3 Ergebnis: Stufen aller starren Graphen bis 9 Knoten

Gezählt wird die kleinste Stufe, die der Beweiser zeigt. Das ist eine obere Schranke. Untere Schranken für die Schwierigkeit gibt es nur durch Kodierungen (12.4, 12.6); methodenbezogene untere Schranken gibt die exakte Suche in 12.7.

| n | starr | Stufe 2 | Stufe ≤ 3 | Stufe 4 | Stufe 5 | Stufe ≥ 6 |
|---|---|---|---|---|---|---|
| 2 | 1 | 1 (K₂) | 0 | 0 | 0 | 0 |
| 3 | 1 | 0 | 1 | 0 | 0 | 0 |
| 4 | 2 | 0 | 2 | 0 | 0 | 0 |
| 5 | 8 | 0 | 7 | 1 (K₂,₃) | 0 | 0 |
| 6 | 44 | 0 | 40 | 4 | 0 | 0 |
| 7 | 392 | 0 | 367 | 24 | 1 (F₇) | 0 |
| 8 | 6309 | 0 | 6059 | 245 | 5 | 0 |
| 9 | 182181 | 0 | 178310 | 3809 | 62 | 0 |

- Logs: `logs/level_n2..8.log` enthalten jeden Graphen durch den Beweiser (n = 8 in 236 s). `logs/level_fast_n8.log` und `logs/level_fast_n9.log` laufen mit Vorfilter (n = 9 in 411 s).
- Der Vorfilter schickt nur Graphen außerhalb der Hülle aus Δ, Verkleben und G2 in den Beweiser. Die Hülle ist selbst ein Zertifikat mit 3-Term-Gleichungen. Bei n = 8 stimmen beide Läufe überein.
- Bei n = 9 setzt sich 178310 zusammen aus 177964 (Hülle) und 346 (Beweiser).
- Kontrollsumme: Bis 9 Knoten gibt es 188938 starre Graphen. Mit den 78899 nicht starren ergibt n = 9 genau die 261080 zusammenhängenden Graphen.

**Satz 6 (rechnergestützt).** Jeder starre Graph mit höchstens 9 Knoten hat Stufe ≤ 5.
- Stufe ≤ 4 zeigt der Beweiser für alle bis auf 68 Graphen: F₇, fünf Graphen auf 8 Knoten und 62 auf 9 Knoten (Abschnitt 12.6).
- Die fünf auf 8 Knoten sind `G?Bepw`, ``G?bF`w``, ``G?`cno``, ``G?`c~_`` und ``G?q`v_``. Jeder ist F₇ plus ein Knoten vom Grad 2.

Folgerungen:
- (a) **Unbedingt:** Für jedes S mit höchstens zwei Primzahlen ist R_S(G) für jeden starren Graphen mit ≤ 9 Knoten effektiv aufzählbar (Baker, Vojta, Bajpai–Bennett).
- (b) **Unbedingt, jedes S:** Das gilt für alle Graphen der Stufe ≤ 3. Bis 9 Knoten sind das 184787 der 188938 starren Graphen.
- (c) **Bedingt auf `FourTermEquation`:** Für jedes S gilt es für alle starren Graphen mit ≤ 9 Knoten außer den 68.

### 12.4 Die fünf Restgraphen

| Graph | Struktur | Stufe | Untere Schranke |
|---|---|---|---|
| `G?qreW` | starres Stück {0,1,4,5,7} aus drei Dreiecken; Viererkreis 5-2-6-3 an 5; Kante 6-1 | 4 | **kodiert die allgemeine 4-Term-Gleichung** (S ⊇ {2,3}) |
| ``GCR`sw`` | Raute {0,3,5,7}; Fünferkreis 5-1-4-6-2 durch 5, zusätzlich durch 4-7 und 6-3 mit der Raute verbunden | 4 | **kodiert die allgemeine 4-Term-Gleichung** (S ⊇ {2,3}) |
| `GCpdjo` | Dreiecke {0,3,6}, {2,5,6}, {1,4,7}; Brücken 0-4, 3-7, 1-5, 2-7 | 4 | offen: keine Kodierung gefunden |
| `GCZJdg` | Raute {0,3,5,7} und Dreieck {1,4,5} mit gemeinsamem Knoten 5; dazu 2 (an 4, 6, 7) und 6 (an 1, 2, 3) | 4 | wie GCpdjo |
| `GCXmdo` | Raute {0,3,6,7} und Stück {1,2,4,5,7} mit gemeinsamem Knoten 7; dazu Kante 1-6 | 3 | – |

*Warum die Hülle sie verfehlte.* Die Regeln waren zu eng. Es fehlten etwa "Viererkreis an einem Knoten eines starren Stücks, dessen Gegenecke mit einem zweiten Knoten verbunden ist" und "zwei starre Stücke mit einem gemeinsamen Knoten und einer Kante dazwischen". Der Beweiser findet solche Zertifikate selbst.

**GCXmdo hat Stufe 3.**
- Im Turmbild liegen beide Stücke auf Geraden durch φ(7). Stehen sie senkrecht, liegen 1 und 6 weder in einer Zeile noch in einer Spalte.
- Arithmetisch: Mit λ als relativem Maßstab des zweiten Stücks führt die Kante 1-6 auf e − cλ = K mit festen c, K. Das ist eine 3-Term-Gleichung (Baker), also für jedes S effektiv.

**Kodierung bei G?qreW** (S ⊇ {2,3}).
- Fixiere das Stück durch x₇=0, x₄=1, x₁=2, x₀=−1, x₅=3; alle sieben Kanten haben Differenzen in {±1, ±2, ±3, 4}.
- Sei (v₁..v₄) eine beliebige nichtdegenerierte Lösung. Setze s, t, u := v₁/v₄, v₂/v₄, v₃/v₄; dann gilt s + t + u = −1 = x₁ − x₅.
- Mit x₂ = 3+s, x₃ = 3+t und x₆ = 3+s+t ist der Viererkreis alternierend, und die Kante 6-1 hat die Differenz u.
- Das ist eine Realisierung, außer wenn s = t, s oder t ∈ {−4,…,−1} oder u ∈ {1,2,3}. Jede Ausnahme hinterlässt eine 3-Term-Gleichung (Baker).
- Also gilt für jedes S ⊇ {2,3}: Ist R_S(G?qreW) effektiv aufzählbar, so ist es auch die allgemeine 4-Term-Gleichung.
- Probe mit der Liste von Bajpai–Bennett (`code/encode4_check.py`): 1182 von 1360 geordneten Klassen werden realisiert. Alle 178 Ausfälle liegen auf den vorhergesagten Hyperebenen, und 61 von 62 primitiven Lösungen werden in einer Anordnung getroffen.

**Kodierung bei GCR`sw** (S ⊇ {2,3}).
- Fixiere die Raute durch x₇=0, x₃=1, x₀=2, x₅=3; dann ist sogar die Nichtkante 3-5 eine Einheit. Der Weg 7-4-6-3 gibt p + q + r = 1.
- Setze x₄ = p, x₆ = p+q, x₁ = 3+p und x₂ = 3−r (zwei Parallelogramme). Alle Kanten sind dann automatisch S-Einheiten.
- Kollisionen sind lineare Zusatzbedingungen und führen auf 3-Term-Gleichungen.
- Probe: 1165 von 1360 Klassen werden realisiert, alle Ausfälle sind vorhergesagt, und 62 von 62 primitiven Lösungen werden getroffen.

**GCpdjo und GCZJdg.**
- Die naheliegenden Konstruktionen ergeben keine freie 4-Term-Gleichung, sondern Systeme. Bei GCZJdg etwa macht ein Parallelogramm für den Knoten 2 die beiden übrigen Bedingungen nicht automatisch erfüllt. Es bleiben eine 4-Term-Gleichung und eine zusätzliche Einheitenbedingung.
- Ob die beiden Graphen so schwer sind wie die allgemeine 4-Term-Gleichung, ist offen. Fest steht nur: Der Beweiser findet keine Strategie mit höchstens 3 Termen, die gegen alle abstrakten Verschwindensmuster gewinnt. Ob echte Realisierungen eine solche Strategie verhindern, ist nicht geprüft.

### 12.5 Grenzen

- Die Stufe ist eine Aussage über Herleitungen aus Kreisgleichungen, und der Beweiser liefert nur obere Schranken.
  - Untere Schranken für die Schwierigkeit gibt es nur durch Kodierungen: K₂,₃ (4), F₇ (5), A₅ (5, NOTE_An.md Satz B), `G?qreW` und ``GCR`sw`` (4). Methodenbezogene untere Schranken (exakte Stufe) stehen in 12.7 und NOTE_An.md §6.
  - Für ``H?B@`zI`` (5) gibt es nur eine Probe (12.6); A₅ ist durch NOTE_An.md, Satz B erledigt.
- Für die fünf Graphen auf 8 Knoten mit Stufe 5 überträgt sich die Kodierung von F₇ nicht unmittelbar, weil der zusätzliche Knoten eine Bedingung stellt. Das ist nicht geprüft.
- Der Starrheitstest ist im Allgemeinen coNP-vollständig (Hellmuth 2013, Abschnitt 13). Bis 9 Knoten entscheidet die Suche trotzdem jeden Graphen in Millisekunden.

### 12.6 Die Graphen mit Stufe 5 bis 9 Knoten

Logs: `logs/level5_structure.log`, `logs/level5_noF7.log`, `logs/basic_sprime.log`.

- Es sind 68 Graphen: 1 auf 7, 5 auf 8 und 62 auf 9 Knoten. **56 enthalten F₇, 12 nicht.**
- Von den 12 sind vier kantenminimal starr: ``H?AFCp{`` und ``H?B@`zI`` mit 12 Kanten, ``H?ABvI[`` und ``H?`FBqs`` mit 13 Kanten. Die übrigen acht enthalten ``H?AFCp{`` oder ``H?B@`zI``.

Die vier Graphen im Einzelnen:
- ``H?AFCp{`` **= A₅** aus KLP 2002.
  - Aufbau: Nabe 8; Viererkreise 8-1-6-2 und 8-3-7-4; Speiche 8-5-0; Weg 6-0-7.
  - Herleitung: Der Kreis 8-1-6-0-5 gibt eine 5-Term-Gleichung. Danach folgen nur 4-Term-Schritte mit Konstante.
- ``H?B@`zI``: zwei **disjunkte** Viererkreise 5-0-8-1 und 6-2-7-3.
  - Ihre Diagonalen 5-8 und 6-7 sind durch die Kanten 5-7 und 8-6 verbunden; dazu kommt der Weg 7-4-8.
  - Der Fünferkreis 5-0-8-4-7 gibt die 5-Term-Gleichung.
- ``H?`FBqs``: drei Viererkreise durch den Knoten 2, also Q₃ ohne einen Knoten (für sich nicht starr). Dazu kommen die Wege 0-4-7 und 1-5-8.
- ``H?ABvI[``: wie F₇ mit Nabe 6 und Viererkreisen 6-1-7-2 und 6-3-8-4.
  - Die Gegenecken 7 und 8 sind nicht durch eine Kante verbunden, sondern über die Raute {0,5,7,8}.
  - Das ergibt eine 5-Term-Gleichung mit einem festen Koeffizienten aus der Raute.
  - Der Graph enthält Dreiecke und ist daher nicht basisch.

**Basische S-prime Graphen** (Abschnitt 13; `code/basic_sprime.py`).
- Jeder starre Graph mit 3 bis 8 Knoten enthält K₃, K₂,₃ oder F₇. Basisch sind dort also nur K₃, K₂,₃ und F₇; das passt zu KLP (bis 6 Knoten nur K₃ und K₂,₃).
- Auf 9 Knoten gibt es genau drei basische: A₅, ``H?B@`zI`` und ``H?`FBqs``.
  - Kriterium: starr, kantenminimal und ohne K₃, K₂,₃, F₇.
  - Die Kandidatenliste ist vollständig, weil der Vorfilter jeden dreiecksfreien starren Graphen an den Beweiser gibt.
- Alle sechs basischen Graphen bis 9 Knoten tragen die höchsten Stufen: 3, 4, 5, 5, 5, 5.

**Die Familie A_n** (`code/an_family.py`): A₃ = K₂,₃ hat Stufe 4. A₄ = F₇, A₅, A₆ und A₇ haben Stufe 5.
- Vermutet, aber nicht bewiesen: Stufe(A_n) ≤ 5 für alle n ≥ 4. Gerechnet ist das nur für n ≤ 7.
  - Beweisidee: Der Kreis durch Nabe, ersten Viererkreis, erste Wegkante und Speiche gibt eine 5-Term-Gleichung. Jeder weitere Kreis Nabe–Speiche–Wegkante–Speiche enthielte danach nur einen bekannten Rahmen und drei neue Kanten.
  - Diese Invariante bleibt nicht automatisch erhalten (NOTE_An.md §5). Dass fünf Terme für die Effektivität reichen, zeigt NOTE_An.md, Satz A auf anderem Weg (Lemma 4′).
- Die Vermutung, A_n entspreche der (n+1)-Term-Gleichung, stimmt also nicht.

**Kodierungsprobe** (`code/encode5_check2.py`).
- Für S={2,3} wurden alle Klassen nichtdegenerierter 5-Term-Lösungen mit Exponenten ≤ 2 gesucht: 452 Stück.
- Für jede Klasse wird eine Realisierung explizit gebaut, mit allen Rollenverteilungen und 18 festen Ergänzungen der restlichen drei Knoten.

| Graph | realisierte Klassen | einzige Ausnahme |
|---|---|---|
| F₇ (Kontrolle, vgl. Satz 5) | 451/452 | (1,1,1,1,−4) |
| ``H?B@`zI`` | 451/452 | (1,1,1,1,−4) |
| A₅ | 451/452 | (1,1,1,1,−4) |

Das ist eine Probe, kein Beweis.
- Ein Beweis wie bei Satz 5 müsste zeigen, dass nur Lösungen mit vier gleichen Einträgen alle Rollenverteilungen verbieten.
  - **Für A₅ erledigt (NOTE_An.md, Satz B):** Die Ausnahme ist ein Artefakt der alternierenden Ergänzungen; A₅ und F₇ tragen auch (1,1,1,1,−4). Die Reduktion für A₅ ist damit unbedingt, die beiden folgenden Punkte gelten nur noch für ``H?B@`zI``.
- Kollisionen sind lineare Relationen. Ausnahmen führen daher auf 4-Term-Gleichungen mit festen Koeffizienten, nicht auf Baker, und die Reduktion gilt relativ zur 4-Term-Gleichung.
- Unter `FourTermEquation` hieße das für jedes S: Wer R_S(A₅) oder R_S(``H?B@`zI``) effektiv aufzählt, erhält effektive Schranken für alle 5-Term-Klassen, die die Konstruktion trifft.
- Die Probe mit S={2} (`code/encode5_check.py`) trennt nichts, weil es dort nur zwei 5-Term-Klassen gibt.

### 12.7 Suche nach Stufe 6 (Fortsetzung 2, 2026-12-10 ab 08:26 CET)

- **Suche.** `code/basic_search.py` arbeitet auf `geng -Ct n`, also zweifach zusammenhängend und dreiecksfrei.
  - Pro Graph: Turm-Test; Starrheit; Kanten-Minimalität und kein bekannter basischer Teilgraph ("basisch").
  - Dann obere Schranke durch Verkleben aus K₂,₃ ("Z4") bzw. aus K₂,₃ und den basischen Graphen der Stufe ≤ 5 ("Z5"), sonst durch den Beweiser.
  - Vollständigkeit für basische Graphen: Ein basischer S-primer Graph außer K₃ ist dreiecksfrei, sonst wäre K₃ ein echter S-primer Teilgraph. Er ist auch zweifach zusammenhängend: Bei einem Schnittknoten v legt man den einen Teil auf die Zeile und den anderen auf die Spalte durch v und erhält eine Turm-Einbettung. Die Listen basischer Graphen auf 10–12 Knoten sind daher vollständig, wenn der Code stimmt. Für die Stufen nicht basischer Graphen mit Dreiecken gilt das nicht.
- **n = 10** (`logs/basic_search_n10.log`): 1607 starre Graphen. Basisch sind 3: ``I??FEqsZ?`` (Stufe 4), ``I?AEF_mV?`` (5) und ``I?qa`boBo`` (4). Höchste Stufe 5.
- **n = 11** (`logs/basic_search_n11.log`): 19393 starre Graphen, davon 37 basisch (5 mit Stufe 4, 29 mit 5, 3 mit 6). Beweiser-Stufe 6 haben (`logs/level6_n11.txt`):
  - basisch: ``J???FAW`b{?`` (T3), ``J??E@_KBv`?`` (T3′) und ``J?AA@r_u?N?`` (W);
  - nicht basisch: ``J?AEB?WwG}?`` und ``J?BDB?WwG}?``.
- **Gegenprobe** (`logs/replay_level6_S2.log`): Die Stufe-6-Strategien, nachgespielt an allen S={2}-Realisierungen mit Exponenten ≤ 4, zeigen keinen Befund. Es waren 16224, 26490, 5594, 6270 und 2424 Realisierungen.
- **Struktur.**
  - T3 hat eine Nabe mit drei Vierecken; deren ferne Ecken sind über einen Krallenknoten verbunden, das 6-Term-Gegenstück zu F₇. Sind alle Vierecke Parallelogramme, so gilt X = s_i + t_i + a_i für i = 1, 2, 3: dreimal dieselbe Zahl als Summe dreier Einheiten.
  - T3′ hat dasselbe System, ein Arm ist umgekehrt.
  - W ist mit Parallelogrammen gleichwertig zu **einer** 6-Term-Gleichung u₀ + u₁ = u₂ + e + a + b; die Knotenwerte stehen in `code/level6_lower.py`.
- **Untere Schranken (exakt).** `code/exact_level.py` sucht über **alle** Herleitungen nach 12.1, mit derselben Hülle wie der Beweiser. Validierung: K₂,₃ hat alle 30 S={2}-Realisierungen auf Stufe 4, F₇ hat Maximum 5 (`logs/exact_level_validate.log`).
  - T3: x = (0: −18, 1: −36, 2: 6, 3: −12, 4: −4, 5: −9, 6: −9/2, 7: −30, 8: −16, 9: −27/2, 10: 0). Mit k ≤ 5 gibt es keine Herleitung, mit k = 6 schließt sie (`logs/level6_lower.log`).
  - Für T3′ gilt dasselbe mit umbenannten Werten. **Also Stufe(T3) = Stufe(T3′) = 6.**
  - W: Ein erster Lauf mit einer früheren Fassung von `code/w_lower.py` (Ausgabe nicht im Repository) prüfte die drei kleinsten Kandidaten. Sie haben wiederholte Werte, also zufällige kleine Relationen, und schließen alle schon mit 5. Der veröffentlichte Lauf (`logs/w_lower.log`) schließt solche Kandidaten aus und findet im Suchbereich keinen übrigen. Ein Zeuge fehlt noch.
- **Folge.** Satz 6(a) lässt sich mit dieser Methode nicht auf 11 Knoten ausdehnen: T3 braucht für S={2,3} eine 6-Term-Gleichung. Ob R_S(T3) für |S| = 2 trotzdem effektiv ist, bleibt offen.
- **n = 12** (`logs/basic_search_n12.log`, Zusammenfassungen in `logs/basic_search_n12_summaries.log`; 12 Teile, ~08:27–11:14 CET):
  - 524386 Graphen, so viele wie `geng -Ctu 12` zählt; davon 323962 starr.
  - **Keine Stufe 7.** Jeder starre Graph erhält eine obere Schranke ≤ 6: 314555 über Verklebe-Zertifikate (Z4: 255866, Z5: 58689), die übrigen 9407 über den Beweiser. Also gilt Stufe ≤ 6 für alle dreiecksfreien, zweifach zusammenhängenden Graphen mit 12 Knoten.
  - Basisch sind 143 Graphen: 10 mit Stufe 4, 131 mit 5 und 2 mit Beweiser-Stufe 6. Die beiden haben je 18 Kanten:
    - ``K??ED@_uDgL_``: zwei unterteilte Dreiecke auf {0,1,2} und {9,10,11}, verbunden durch den Sechserkreis 0-9-1-11-2-10-0;
    - ``K?AA@agUF_?u``: Nabe 10 mit Speichen zu 0, 1, 2, 3, dazu die Knoten 8, 9, 11 vom Grad 4 und vier Knoten vom Grad 2.
  - Nicht basisch mit Beweiser-Stufe 6 sind 26 Graphen.
  - Für die beiden neuen basischen Graphen ist die exakte Stufe nicht berechnet. Ohne Zeugen nach `code/exact_level.py` ist 6 nur eine obere Schranke.

## 13. Neuheitsprüfung (Fortsetzung, 01:03–01:25 CET)

Ein Hintergrund-Agent hat gesucht und gelesen. Die mit ✓ markierten Aussagen habe ich selbst im heruntergeladenen Text nachgeprüft.
- Die Downloads lagen nur im Arbeitsbereich der Sitzung. Textauszüge daraus liegen lokal unter `lit/` und werden nicht veröffentlicht.
- Gesucht wurde über Web-Suche, zbMATH, OpenAlex, Semantic Scholar (teilweise), arXiv, Zenodo und GitHub.
- MathSciNet, Google Scholar, Project Euclid und die CUP-Kapitel waren nicht zugänglich.

**Graphentheorie: "starr" = S-prim.**
- ✓ Klavžar, Lipovec, Petkovšek, *On subgraphs of Cartesian product graphs*, Discrete Math. 244 (2002) 223–230.
  - Ein *plotting* ist eine Zeichnung in der Ebene, in der benachbarte Knoten dieselbe Abszisse oder dieselbe Ordinate haben. Es ist trivial, wenn alle Knoten auf einer Geraden liegen.
  - S-prim heißt: Es gibt nur triviale plottings. Für zusammenhängende Graphen ist ein nichttriviales plotting genau eine Turm-Einbettung, also ist "starr" dasselbe wie S-prim.
  - Älterer Name: "quasiprime" (Lamprey–Barnes 1981).
  - *Basisch* S-prim heißt: S-prim ohne echten S-primen Teilgraphen auf ≥ 3 Knoten. Bis 6 Knoten sind das nur K₃ und K₂,₃.
  - Thm 6 gibt die Familie A_n mit 2n−1 Knoten und 3n−3 Kanten; A₃ = K₂,₃, und A₄ ist F₇.
- Klavžar–Peterin, J. Graph Theory 49 (2005) 302–312, nur vom Agenten gelesen: Eine 2-Färbung der Kanten, bei der jeder induzierte zweifarbige Kreis mindestens dreimal die Farbe wechselt. Das ist die Rot/Blau-Form aus Abschnitt 4.
- ✓ Hellmuth, *On the complexity of recognizing S-composite and S-prime graphs*, Discrete Appl. Math. 161 (2013); gelesen wurde arXiv:1205.0991v5.
  - Thm 2.12: S-zusammengesetzt zu sein ist NP-vollständig.
  - Thm 2.15: S-prim zu sein ist coNP-vollständig. Die Reduktion geht über Pfad-k-Färbungen von Monotone 1-in-3-SAT aus.
  - Mit Satz 2 folgt: **"R_S(G) endlich für jedes S" ist coNP-vollständig.** Das beantwortet die Komplexitätsfrage aus dem Feedback.
- Neu gegenüber den gelesenen Texten ist die Liste der basischen S-primen Graphen bis 9 Knoten (12.6). Gezielt danach gesucht wurde nicht.

**Arithmetik.**
- ✓ Evertse–Győry, *Finiteness criteria for decomposable form equations*, Acta Arith. 50 (1988) 357–379, Thm 2′.
  - Betrachtet wird F(x) ∈ R*, x ∈ R^m, mit Nebenbedingungen l(x) ≠ 0 für l ∈ 𝓛.
  - Für jeden endlich erzeugten Ring R gibt es genau dann endlich viele paarweise linear unabhängige Lösungen, wenn jeder 𝓛-zulässige Teilraum der Dimension ≥ 2 𝓛₀-nichtdegeneriert ist.
- *Übersetzung* (eigene Rechnung, in der Literatur nicht gefunden). Setze F = ∏_{uv∈E}(X_u − X_v) mit X_{v₀} = 0, 𝓛₀ = Kantenformen, 𝓛 = alle X_u − X_v und R = ℤ_S.
  - Ein zulässiger, degenerierter Teilraum V mit dim V ≥ 2 zerlegt die Kantenformen in r = dim V Proportionalitätsklassen, deren Vertreter auf V linear unabhängig sind.
  - Sei y_u der Koeffizient von Klasse 1 in X_u|_V und z_u eine generische Kombination der übrigen Koeffizienten. Das ergibt eine Turm-Einbettung.
  - Umgekehrt spannt eine Turm-Einbettung (y, z) einen solchen Teilraum auf: Er hat nur zwei Klassen, und Zulässigkeit ist dasselbe wie Injektivität.
  - Der arithmetische Teil von Satz 2 folgt also direkt aus Thm 2′, sogar über Zahlkörpern.
  - Satz 1 folgt entsprechend aus Thm 3 dort. Das ist nicht im Einzelnen nachgerechnet.
- GHT II, Autorenfassung, nur vom Agenten geprüft: Der Beweis von Thm 5.1 (a ⇒ c) arbeitet mit Darstellungen, die "possibly have other edges", also nicht-induziert. Die entstehende degenerierte Klasse liefert direkt eine S-Turm-Einbettung.
- ✓ **Mögliche Lücke in GHT II** (Autorenfassung, lokaler Textauszug, nicht veröffentlicht; Beweis von Thm 4.1(ii) für K_{m,n}).
  - Der Beweis wählt zwei Knoten P, Q und erhält ≥ 3 Lösungen von αx + αy = 1 mit α = 1/(x_Q − x_P). Daraus folgert er Endlichkeit mit Theorem A (Evertse).
  - Theorem A beschränkt aber nur die Lösungen bei festem α, und α hängt von der Realisierung ab.
  - Richtig ist der Weg über EGST 1988, wie in GHT I Lemma 10.2: Nur endlich viele α (bis auf Einheiten) haben ≥ 3 Lösungen. Das ist ineffektiv.
  - Die Aussage stimmt also, der Beweis in dieser Fassung ist unvollständig. Die Journalfassung habe ich nicht geprüft.
- Győry, arXiv:1901.11289, §3, nur vom Agenten gelesen: Effektive Schranken gibt es, wenn der Dreiecksgraph der Linearfaktoren zusammenhängt oder über einen Graphen H verbunden ist. Das ist der Rahmen von GHT II Thm 7.1–7.2. K₂,₃ und F₇ haben keine Dreiecke und liegen außerhalb.

**Urteil:**

| Aussage | Stand |
|---|---|
| Satz 1 | im Kern bekannt (EG 1988 Thm 3; Beweis von GHT II Thm 5.1); die Form mit zwei Koordinaten nicht gefunden |
| Satz 2, arithmetisch | direkte Folge von EG 1988 Thm 2′; für Graphen nicht ausgesprochen gefunden |
| Satz 2, graphentheoretisch | bekannt: S-prim (Lamprey–Barnes 1981, KLP 2002, Klavžar–Peterin 2005) |
| Komplexität | bekannt: coNP-vollständig (Hellmuth 2013) |
| Satz 4 (K₂,₃ ⟺ 4 Terme) | Endlichkeit bekannt (EGST 1988); effektive Äquivalenz nicht gefunden |
| Satz 5 (F₇ ⟺ 5 Terme) | nicht gefunden; F₇ = A₄ |
| Lemma 3 (Lückenlemma) | nicht gefunden; elementar, verwandt mit dem Beweis von CHKT 2015, Thm 1.2 |
| Stufen, Beweiser, Satz 6 | nicht gefunden; gezielt gesucht wurde nicht |
| basische S-prime Graphen auf 9 Knoten | nicht gefunden; gezielt gesucht wurde nicht |

- Zitationsnetz (OpenAlex, vom Agenten): GHT I wird nur von Evertse–Győry 2015, CHKT, GHT II und Bertók–Győry–Hajdu–Schinzel 2018 zitiert. GHT II wird nur von BGHS zitiert.
- KI-Repositorien: Nur `teal-sea/zeta-lab` (Erdős #126) benutzt nicht-induzierte S-Einheiten-Differenzgraphen. Ein Endlichkeitskriterium gibt es dort nicht. In `google-deepmind/formal-conjectures` gibt es nichts dazu.
