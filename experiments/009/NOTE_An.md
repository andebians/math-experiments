# Experiment 009, Zusatznotiz: Die Familie A_n mit höchstens fünf Termen

Arbeitsnotiz (Deutsch), mit NOTE.md als Experiment 009 abgelegt. Stand 2026-12-10, etwa 10:20 CET (Abschnitt 6a neu: Satz B); am Nachmittag §0 an §3 angeglichen (n ≥ 3). Sie ergänzt NOTE.md (Bezeichnungen aus §1, Lemma 4 aus §4, Stufe aus §12.1).

## 0. Ergebnis

- **Satz A.** Für jedes n ≥ 3 und jedes endliche S lassen sich die normierten Realisierungen von A_n effektiv aufzählen, sobald nichtdegenerierte Lösungen von u₁+…+u_k = 0 in U_S für k = 3, 4, 5 effektiv beschränkt sind (bei n = 3 genügen k = 3, 4).
  - Es kommen nur diese Gleichungen vor, mit Koeffizienten 1, die schon vor der Rechnung feststehen.
  - Der Beweis gilt für alle n gleichzeitig, ohne Induktion über n.
- **Korollar (unbedingt).** Hat S höchstens zwei Primzahlen, so ist R_S(A_n) für **jedes** n effektiv berechenbar. Die Schranken liefern Baker (k = 3), Vojta 1983 (k = 4) und Bajpai–Bennett Thm 1 (k = 5).
- **Schlüssel ist Lemma 4′.** Das Blockketten-Lemma (NOTE.md, Lemma 4) gilt schon für die Kreise **einer** Kreisbasis. Die Termzahl ist dann durch die Länge des längsten Basiskreises beschränkt, nicht durch den Umfang. A_n hat eine Basis aus zwei Vierer- und n−3 Fünferkreisen.
- **Abgrenzung (Abschnitt 6).** Satz A ist eine obere Schranke. Davon getrennt sind zwei weitere Aussagen:
  - die methodenbezogene Untergrenze für die Termzahl: Stufe 5 nach 12.1, belegt für A₄–A₇;
  - die Kodierung der 5-Term-Gleichung: bewiesen für A₄ = F₇ (NOTE.md, Satz 5) und für A₅ (Satz B).
- **Satz B (Abschnitt 6a, rechnergestützt mit exakter Arithmetik).** A₅ kodiert jede nichtdegenerierte Lösung von v₁+…+v₅ = 0, und zwar **ohne Ausnahme**: Sie erscheint als Fünferkreis Z(2,3) einer injektiven Realisierung.
  - Die beobachtete Ausnahme (1,1,1,1,−4) ist keine Eigenschaft von A₅. Auf genau dieser Klasse scheitert die Familie F aus dem Beweis (bewiesen); die älteren alternierenden Proben scheiterten an derselben Klasse. A₅ trägt sie mit einer anderen Ergänzung, F₇ ebenso.
  - Für 2 ∈ S folgt: 3-, 4- und 5-Term-Schranken ⟹ R_S(A₅) effektiv ⟹ 5-Term-Schranken. Für 2 ∉ S ist R_S(A_n) für n ≥ 4 leer (Parität).
- Für Satz A war die Ausweichstrecke über A₅ nicht nötig, weil der allgemeine Beweis nicht stockt.

## 1. A_n und eine kurze Kreisbasis

- **A_n (n ≥ 3), Klavžar–Lipovec–Petkovšek 2002.**
  - Knoten: a, x₁, …, x_n, y₂, …, y_{n−1}.
  - Kanten: a x_i (1 ≤ i ≤ n), x₁y₂, x_iy_i (2 ≤ i ≤ n−1), x_ny_{n−1} und der Pfad y₂y₃…y_{n−1}.
  - Es gilt |V| = 2n−1, |E| = 3n−3 und A₃ = K₂,₃, A₄ = F₇.
- **Schreibweise.** Setze φ(1) = 2, φ(i) = i für 2 ≤ i ≤ n−1 und φ(n) = n−1. Dann ist x_i genau zu a und y_{φ(i)} benachbart.
- **Kreise.** Jedes x_i hat Grad 2, und die y_j bilden einen Pfad. Also geht jeder Kreis durch a, und die Kreise entsprechen den Paaren i < j:
  - Z(i,j) = a x_i y_{φ(i)} … y_{φ(j)} x_j a, mit Länge 4 + φ(j) − φ(i).
- **Basis B = {Z(i,i+1) : 1 ≤ i ≤ n−1}.**
  - Es sind n−1 = |E|−|V|+1 Kreise.
  - Jeder enthält eine Kante, die in keinem anderen Basiskreis liegt: a x₁ für Z(1,2), y_iy_{i+1} für 2 ≤ i ≤ n−2 und x_ny_{n−1} für Z(n−1,n). Also sind sie linear unabhängig und bilden eine Basis des Kreisraums.
  - Längen: Z(1,2) und Z(n−1,n) haben 4 Kanten, die übrigen 5.
  - Rechnung: Für n = 3…12 ist das auch die kürzeste Basis (`logs/basis_bound.log`, c_B = 4 für n = 3, sonst 5).

## 2. Lemma 4′ (Blockketten-Lemma für eine Kreisbasis)

**Lemma 4′.** Sei G starr, x eine Realisierung und B eine Basis des Kreisraums über ℚ aus Kreisen.
- Zerlege für jedes C ∈ B die Kreissumme Σ_{e∈C} ±d_e in minimale verschwindende Teilsummen ("Blöcke"); jede Zerlegung ist erlaubt.
- Dann ist der Hypergraph auf E, dessen Hyperkanten alle Blöcke aller C ∈ B sind, zusammenhängend.

*Beweis.*
- Jede Kante liegt auf einem Kreis (Lemma 2(e)), also im Träger eines Basiskreises. Sonst hätte jede ℚ-Kombination von Basiskreisen dort den Eintrag 0.
- Sei I eine Zusammenhangskomponente mit I ≠ E. Setze λ_I(z) := Σ_{e∈I} z_e d_e für Vektoren z ∈ ℚ^E (Kanten orientiert wie in §1).
- Für C ∈ B ist C ∩ I eine Vereinigung von Blöcken, also λ_I(z_C) = 0, wobei z_C der vorzeichenbehaftete Inzidenzvektor ist.
- Jeder Kreis C′ hat z_{C′} = Σ_{C∈B} μ_C z_C mit μ_C ∈ ℚ. Da λ_I linear ist, folgt Σ_{e∈C′∩I} ±d_e = 0 für **jeden** Kreis C′.
- Das ist genau die Voraussetzung im Beweis von Lemma 4. Wie dort liefert der Beweis (⇒) von Satz 1 eine S-Turm-Einbettung, im Widerspruch zur Starrheit.
  - Die Koordinaten sind y = Potential von d auf I und z = Potential von d auf E∖I.
  - Injektiv ist sie, weil x = y + z injektiv ist. ∎

*Bemerkung.* Lemma 4 benutzt alle Kreise, und Blöcke können dort so lang wie der Umfang werden; bei A_n ist das n+2. Lemma 4′ braucht nur die Basiskreise.

## 3. Satz A und Beweis

**Satz A.** Sei n ≥ 3, S endlich und |E| = 3n−3. Für k = 3, 4, 5 (bei n = 3 nur k = 3, 4) gelte h(u_i/u_j) ≤ B_k für jede nichtdegenerierte Lösung von u₁+…+u_k = 0 in U_S.
- Dann gilt für jede normierte Realisierung von A_n und jede Kante e: h(d_e) ≤ (3n−4)·max_k B_k.
- Insbesondere ist R_S(A_n) effektiv aufzählbar.
- Allgemein: Jeder starre Graph G mit einer Kreisbasis aus Kreisen der Länge ≤ c ist mit k ≤ c Termen effektiv aufzählbar, mit Schranke (|E|−1)·max_{k≤c} B_k.

*Beweis.*
- Sei x normiert: x_a = 0 und d_{e₀} = 1 für die feste Kante e₀.
- Nach Lemma 4′ für die Basis aus Abschnitt 1 gibt es zu jeder Kante e eine Kette von Blöcken β₁, …, β_r mit e₀ ∈ β₁, e ∈ β_r und gemeinsamen Kanten aufeinanderfolgender Blöcke. Auf einer kürzesten Kette bringt jeder Block eine neue Kante, also r ≤ |E|−1.
- Ein Block β ⊆ C ∈ B mit k Kanten ergibt mit u_f := ±d_f eine nichtdegenerierte Lösung von u₁+…+u_k = 0 in U_S. Das liegt an −1 ∈ U_S und an der Minimalität.
  - Für f, g ∈ β ist h(d_f/d_g) = h(u_f/u_g) ≤ B_k.
  - Für k = 2 ist d_f/d_g = ±1.
  - Es gilt k ≤ |C| ≤ 5.
- Multiplizieren längs der Kette und Subadditivität der Höhe ergeben h(d_e) ≤ r·max B_k.
- Algorithmus: Zähle alle d ∈ U_S^E mit dieser Höhenschranke auf. Behalte diejenigen, die alle Kreisgleichungen erfüllen und deren Potential (x_a = 0) injektiv ist. ∎

**Die drei Prüfpunkte.**
1. **Koeffizienten.** Jeder Aufruf betrifft u₁+…+u_k = 0, die Vorzeichen stecken in den Einheiten. Die Koeffizienten (alle 1) hängen weder von n noch von früheren Lösungen ab. Bei den Rahmen-Herleitungen aus 12.1 ist das anders: Dort entstehen die Koeffizienten c_F aus früher bestimmten Verhältnissen. Sie sind zwar effektiv, aber nicht vorab bekannt.
2. **Verschwindende Teilsummen.** Jede verschwindende Summe zerfällt in minimale verschwindende Teilsummen (Induktion: minimale abspalten, der Rest verschwindet).
   - Blöcke haben ≥ 2 Terme, weil Einheiten ≠ 0 sind. Wegen der Minimalität sind sie nichtdegeneriert.
   - Für eine praktische Aufzählung durchläuft man je Basiskreis die Zerlegungsmuster: 11 bei fünf Kanten (eins mit 5, zehn mit 2+3), 4 bei vier Kanten (4, dreimal 2+2).
   - Lemma 4′ gilt für **jede** Zerlegung, also muss man keine bevorzugte wählen.
3. **Vollständigkeit.** Jede Realisierung ist nach Definition injektiv, und Lemma 4′ gilt für sie. Also erfüllt jede die Höhenschranke und steht in der Liste.
   - Die Injektivität geht genau an einer Stelle ein: Sie macht die Turm-Einbettung im Widerspruchsbeweis injektiv.
   - Nichtinjektive Lösungen der Kreisgleichungen dürfen unzusammenhängende Blockhypergraphen haben, zum Beispiel K₂,₃ mit zwei alternierenden Vierecken und x₁ = x₃. Sie sind keine Realisierungen und fallen beim Filtern heraus.

## 4. Korollar für höchstens zwei Primzahlen

**Korollar A.** Hat S höchstens zwei Primzahlen, also über ℚ höchstens drei Stellen, so ist R_S(A_n) für jedes n ≥ 3 effektiv berechenbar, mit h(d_e) ≤ (3n−4)·max(B₃, B₄, B₅).
- Die Schranken für B₃, B₄ und B₅ stammen aus Baker bzw. Győry–Yu (jedes S), Vojta 1983 (k = 4, höchstens 3 Stellen) und Bajpai–Bennett Thm 1 (k = 5, höchstens 3 Stellen). Quellenlage wie in NOTE.md §2.
- Der Satz benutzt nur die Form u₁+…+u_k = 0 ohne weitere Koeffizienten. Die Frage, ob dort feste Koeffizienten erlaubt sind, stellt sich also nicht.
- Unbedingt, ohne `FourTermEquation`. Für |S| = 1 ist die Aufzählung nach Lemma 3 auch praktisch.
- Für |S| ≥ 3 bleibt R_S(A_n) für n ≥ 4 effektiv offen: k = 4 nur bedingt (`FourTermEquation`), k = 5 offen. A₃ = K₂,₃ braucht nur k ≤ 4.
- Allgemein für alle starren Graphen mit Basislänge c_B ≤ 5. In der Zählung bis 9 Knoten (`logs/basis_bound.log`) war c_B nie kleiner als die Stufe des Beweisers. Der Rahmen-Beweiser aus 12.1 ist dort also nie schwächer, oft stärker (Stufe 3 bei c_B = 5 oder 6). Satz 6(a) bleibt deshalb die stärkere Aussage für ≤ 9 Knoten. Satz A ergänzt ihn für A_n bei jedem n.

## 5. Vergleich mit den Herleitungen des Beweisers für A₄–A₇

Grundlage ist `code/an_compare.py` mit `logs/an_compare.log`: Die aufgezeichneten Gewinnstrategien wurden über alle Zweige abgeschritten.
- **Gemeinsames Muster.**
  - Der erste Zug ist immer das linke Viereck Z(1,2), mit 4 Rahmentermen.
  - Dann folgt Z(1,3), ein Fünferkreis über x₁ statt x₂.
  - Danach kommt ein Lauf von links nach rechts über die Basis-Fünferkreise Z(i,i+1), je mit 3, 4 oder 5 Rahmentermen, und zum Schluss das rechte Viereck Z(n−1,n).
  - Die Strategiebäume wachsen: 7, 18, 53 und 170 Zustände.
- **Wiederkehrender Schritt.** Das ist der Fünferkreis Z(i,i+1), ausgewertet mit den Rahmen links von y_i.
  - Dass er höchstens 5 Terme hat, ist für jedes n trivial, denn ein Kreis mit 5 Kanten hat höchstens 5 Rahmenterme.
  - Nicht trivial ist der **Abschluss**: Am Ende des Laufs müssen alle Kanten im bekannten Rahmen liegen.
  - Die natürliche Invariante wäre "links von y_i höchstens zwei Rahmen". Sie bleibt nicht automatisch erhalten. Liegen beide Summanden von Y_i = X_i + P_i im unbekannten Rahmen (ein abstrakter Zweig, nicht an Realisierungen geprüft), so kann ein dritter Rahmen entstehen.
  - **Das ist der erste nicht direkt übertragbare Schritt der Rahmen-Herleitung.**
- **Lemma 4′ ersetzt diesen Schritt.** Den Zusammenhang erzwingt die Starrheit für jede Realisierung auf einmal, ohne Buchführung über Rahmen. Deshalb ist Satz A für alle n bewiesen.
- Die Stufe nach 12.1 ist für allgemeines n damit nicht bewiesen; gerechnet ist sie für n ≤ 7. Für die Effektivitätsfrage wird sie nicht mehr gebraucht.

## 6. Drei verschiedene Aussagen über "fünf Terme"

1. **Obere Schranke (bewiesen, alle n ≥ 4).** Satz A: Fünf Terme reichen.
2. **Methodenbezogene Untergrenze (Stufe nach 12.1).** Es gibt S={2}-Realisierungen, für die **keine** Herleitung nach 12.1 mit Schritten ≤ 4 existiert. Das ist eine exakte Suche über alle Herleitungen mit `code/exact_level.py`, validiert an K₂,₃ und F₇.
   - Zeugen: A₄ mit x = (a; x₁…x₄; y₂, y₃) = (0; 1, 2, −4, −1; 3, −5); A₅, A₆ und A₇ in `logs/an_lower.log`.
   - Mit der oberen Schranke des Beweisers folgt Stufe(A_n) = 5 für n = 4, …, 7.
   - Das sagt nur, dass **diese Methode** fünf Terme braucht. Über die Schwierigkeit von R_S(A_n) sagt es nichts.
3. **Kodierung (Reduktion in Gegenrichtung).** Effektive Aufzählung von R_S(A_n) würde effektive 5-Term-Schranken liefern.
   - Bewiesen für A₄ = F₇ (NOTE.md, Satz 5) und für A₅ (Satz B), jeweils ohne Ausnahme. Für n ≥ 6 offen.
   - Das ist eine Aussage über das **Problem**, keine über die Termzahl einer Methode.
   - Umgekehrt folgt aus 2. keine Kodierung, und aus einer Kodierung folgt keine Untergrenze im Sinn von 2.

## 6a. Satz B: A₅ kodiert die 5-Term-Gleichung

**Satz B.** Sei S endlich und v ∈ U_S⁵ eine nichtdegenerierte Lösung von v₁+…+v₅ = 0. Dann gibt es eine injektive S-Realisierung x von A₅, deren Fünferkreis Z(2,3) = a x₂ y₂ y₃ x₃ a der Reihe nach die Kantendifferenzen v_{σ(1)}, …, v_{σ(5)} trägt, für eine Permutation σ. Dabei ist x eine von endlich vielen festen linearen Funktionen von v.

*Beweis.*
1. **2 ∈ S.** Sonst sind alle S-Einheiten 2-adische Einheiten, und eine Summe von fünf davon ist ungerade.
2. **Konstruktionsfamilie F.** Sei w = (w₁, …, w₅) eine Anordnung von v. Setze:
   - a = 0, x₂ = w₁, y₂ = w₁+w₂, y₃ = −(w₄+w₅), x₃ = −w₅. Dann trägt Z(2,3) die Terme w₁, …, w₅; für y₃ − y₂ = w₃ braucht man Σw = 0.
   - x₁ = w₂, also alterniert Z(1,2).
   - Rechts eine von vier Ergänzungen, jeweils mit y₄ = x₄ + x₅, also alternierendem Z(4,5):
     - A_q mit q ∈ {2, −1, ½}: x₄ = −w₄, x₅ = (q−1)·w₅. Dann ist y₄ − y₃ = q·w₅.
     - D: x₄ = −2w₄, x₅ = w₄. Dann ist y₄ = −w₄ und y₄ − y₃ = w₅.
   - Jede Kantendifferenz ist ±2^k·w_i mit k ∈ {−1, 0, 1}, nach 1. also eine S-Einheit. Zu zeigen bleibt nur die Injektivität.
3. **Injektivität (rechnergestützt, exakt über ℚ).** Es gibt 120 · 4 = 480 Wahlen aus Anordnung und Ergänzung. Für jede Wahl ist die Differenz zweier der neun Knotenwerte eine Linearform in v.
   - Ist sie modulo Σv ein Vielfaches einer echten Teilsumme, so verschwindet sie wegen der Nichtdegeneriertheit nie. Sonst beschreibt ihr Verschwinden eine Hyperebene.
   - `code/a5_encoding.py` zerlegt die Hyperebene Σv = 0 rekursiv. In einem Unterraum L wählt es eine Wahl, die auf L nicht identisch scheitert, mit möglichst wenigen Hyperebenen, und verzweigt in L ∩ H für jede ihrer Hyperebenen H.
   - Abbruch: Eine echte Teilsumme verschwindet auf L identisch (alle Punkte degeneriert), oder eine Wahl hat auf L keine Hyperebene (alle nichtdegenerierten Punkte sind gut).
   - Vollständigkeit: Ein Punkt, an dem alle Wahlen scheitern, liegt in einer Hyperebene der gewählten Wahl, also in einem Kind. Übrig bleiben genau die L, auf denen jede Wahl identisch scheitert.
   - Ergebnis nach 5710 Knoten: Übrig bleiben nur die fünf Geraden durch die Anordnungen von (1,1,1,1,−4). Außerhalb dieser Klasse liefert F also stets eine Realisierung; auf der Klasse scheitert F ganz.
4. **Die Klasse (1,1,1,1,−4)** trägt A₅ trotzdem, nur nicht mit F. Für S = {2} ist
   - (a; x₁, …, x₅; y₂, y₃, y₄) = (0; −4, 1, −1, 4, 2; −3, −2, 6)
   - eine injektive Realisierung mit Kantendifferenzen in {±1, ±2, ±4, ±8}, und Z(2,3) trägt (1, −4, 1, 1, 1).
   - Hier ist auch Z(3,4) ein echter Fünferblock, (−1, −1, 8, −2, −4). Z(1,2) und Z(4,5) alternieren.
   - Für v = c·σ(1,1,1,1,−4) mit c ∈ U_S nimmt man das c-Fache. ∎

**Woher die Ausnahme kam.** Satz 5 in NOTE.md und die Probe in NOTE.md §12.6 lassen nur alternierende Vierecke zu. Bei Satz 5 scheitert die Konstruktion genau an der Klasse (1,1,1,1,−4) (dort von Hand bewiesen), bei F nach Schritt 3; bei der Probe in §12.6 ist dasselbe nur beobachtet.
- Auch F₇ = A₄ trägt die Klasse, mit nicht alternierendem linkem Viereck. Für S = {2} ist (a; x₁, …, x₄; y₂, y₃) = (0; −2, 1, 4, −1; 2, 3) eine Realisierung.
- Dort trägt Z(2,3) die Terme (1, 1, 1, 1, −4) und Z(1,2) den echten Viererblock (−2, 4, −1, −1).

**Korollar B.** Sei 2 ∈ S. Ist R_S(A₅) effektiv aufzählbar, so ist C = max h(d_e/d_f) über die normierten Realisierungen effektiv. Dann gilt h(v_i/v_j) ≤ C für jede nichtdegenerierte Lösung von v₁+…+v₅ = 0 in U_S, denn v_i/v_j ist ein Quotient zweier Kantendifferenzen der Realisierung aus Satz B.
- Mit Satz A: 3-, 4- und 5-Term-Schranken ⟹ R_S(A₅) effektiv ⟹ 5-Term-Schranken.
- Wo 4-Term-Schranken vorliegen (|S| ≤ 2, oder bedingt durch `FourTermEquation`), ist R_S(A₅) also genau dann effektiv, wenn die 5-Term-Gleichung es ist. Den Fall k = 3 deckt Baker ab.
- Für 2 ∉ S ist R_S(A_n) für n ≥ 4 leer, weil Z(1,3) ein Fünferkreis ist (Parität).

**Abgrenzung zur Termzahl.**
- Satz B ist eine Aussage über das **Problem**: Jedes Verfahren, das R_S(A₅) effektiv aufzählt, liefert effektive 5-Term-Schranken.
- Satz B ist **keine untere Schranke für die Termzahl** einer Herleitung. Eine Herleitung mit Schritten ≤ 4 widerspräche ihm nicht. Zusammen mit Satz B zeigte sie nur, dass 4-Term-Schranken 5-Term-Schranken nach sich ziehen; das ist weder bekannt noch widerlegt.
- Umgekehrt folgt Satz B nicht aus der exakten Stufe 5 (Abschnitt 6, Punkt 2). Diese schließt nur Herleitungen nach 12.1 mit Schritten ≤ 4 aus, an einzelnen Realisierungen.

## 7. Offene Punkte

1. **Kodierung für n ≥ 6 und für 4 Terme.** A₅ ist erledigt (Satz B).
   - Für n ≥ 6 liegt nahe: Lösung auf Z(2,3), danach Verdopplungsschritte Q_i = X_i, X_{i+1} = 2X_i, P_{i+1} = P_i, zuletzt Z(n−1,n) alternierend. Die Injektivität ist nicht geprüft, und die Zahl der Fälle wächst mit n.
   - Für 2 ∈ S fehlt zur Äquivalenz "R_S(A₅) effektiv ⟺ 4- und 5-Term-Schranken" nur, dass A₅ auch jede nichtdegenerierte 4-Term-Lösung trägt, etwa auf Z(1,2). Das ist nicht untersucht. Für 2 ∉ S geht es nicht: R_S(A₅) ist leer, die 4-Term-Gleichung nicht.
2. Stufe(A_n) ≤ 5 nach 12.1 für allgemeines n: nur bis n = 7 gerechnet (siehe Abschnitt 5).
3. **Neuheit.** Die Zerlegung in minimale verschwindende Teilsummen mit erzwungenem Zusammenhang ist Standardtechnik: Evertse–Győry; Győrys "dreieckig zusammenhängend" ist der Fall c = 3. Die Basisversion ist naheliegend und vermutlich bekannt; das ist nicht geprüft. Neu ist hier höchstens die Anwendung auf A_n.
4. Die mögliche Lücke bei Győry–Hajdu–Tijdeman (GHT II Thm 4.1(ii)) bleibt ein separater Prüfpunkt bis zum Vergleich mit der Journalfassung (NOTE.md §13).

## 8. Rechenchecks

- `code/basis_bound.py` → `logs/basis_bound.log`:
  - c_B(A_n) = 5 für 4 ≤ n ≤ 12;
  - Zählung n = 8, 9: c_B ≥ Stufe des Beweisers in allen Fällen.
- `code/lemma4b_check.py` → `logs/lemma4b_check.log`: Lemma 4′ an echten Realisierungen, für jede Blockzerlegung jedes Basiskreises. Kein unzusammenhängender Blockhypergraph:
  - S={2}, Exponenten ≤ 4: A₃–A₆ mit 30, 236, 2136 und 10878 Realisierungen;
  - S={2,3}, Exponenten ≤ 1: A₃, A₄ mit 916 und 54880 Realisierungen. A₅ wurde durch die Zeitgrenze abgebrochen.
- `code/an_compare.py` → `logs/an_compare.log` (Abschnitt 5); `code/an_lower.py` → `logs/an_lower.log` (Abschnitt 6).
- `code/a5_encoding.py` → `logs/a5_encoding.log`: Schritt 3 von Satz B (5710 Knoten; 86 übrige Unterräume, alle Geraden der Klasse (1,1,1,1,−4)). Die Realisierung aus Schritt 4 wird per assert geprüft. S={2,3}, Exponenten ≤ 2: F trifft 451 von 452 Klassen.
- `code/a5_encoding_brute.py 12` → `logs/a5_encoding_brute.log`: unabhängig nachprogrammiert. Unter 103050 nichtdegenerierten ganzzahligen Vektoren mit |v_i| ≤ 12 scheitert F genau an den 30 Vektoren c·σ(1,1,1,1,−4).
- `code/a5_encoding_check2.py` → `logs/a5_encoding_check2.log`: F₇ trägt (1,1,1,1,−4) für S={2}. S={2,3,5}, Exponenten ≤ 1: F trifft 2254 von 2255 Klassen, es fehlt (1,1,1,1,−4).
