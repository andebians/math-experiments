# Unabhängiges Gutachten zu Experiment 015

**Arbeit:** *Sharp degree bounds for fields of squared distances in complete bipartite configurations*, Working draft 1
**Repository:** `andebians/experiment-015-lean`, Commit `a7d0311` (privat, per `gh` geklont)
**Gutachter:** Claude (Fable 5.2) · **Datum:** 21. Dezember 2026

**Was geprüft wurde.** Gelesen: `015.tex` vollständig (das PDF ist dessen Kompilat; nicht separat Zeile für Zeile verglichen), `DistanceFields.lean`, `README.md`, `REVIEW.md`, `ABSTRACT.md`, `hexagons.py`, `sharp.py`, `verify.sh`, `logs/replay.log`. `SHA256SUMS` stimmt für alle 14 Dateien. Beide Python-Skripte wurden ausgeführt, das Lean-Modul wurde neu gebaut und mit `leanchecker` wiedergegeben. Alle Beweise wurden von Hand nachvollzogen; zusätzlich habe ich zwei eigene Skripte mit exakter Arithmetik geschrieben (`checks/indep.py`, `checks/extra.py`), die nicht auf den Skripten des Repositorys beruhen.

**Was nicht geprüft wurde.** Die zitierte certXiv-Version „008 v5“ habe ich nicht aufgerufen. Die Volltexte von Schönemann (1970), Gold (1973), Bolker–Roth (1980) und Whiteley (1984) lagen mir nicht vor; Aussagen dazu stützen sich auf Abstracts, Suchtreffer und mein Vorwissen und sind unten entsprechend markiert. Die Literatursuche war eine gezielte Websuche (etwa ein Dutzend Anfragen), keine systematische Durchsicht von MathSciNet oder zbMATH.

---

## A. Gesamturteil

**Major revisions required.**

Einen mathematischen Fehler habe ich nicht gefunden. Satz 1 ist nach meiner unabhängigen Prüfung richtig, einschließlich des Spezialisierungsschritts und der Schärfe für jeden zulässigen zweiten Defekt. Das Urteil „major“ beruht auf drei anderen Punkten:

1. Die Beweise sind im Telegrammstil geschrieben. Jeder Schritt ließ sich rekonstruieren, aber ein Zeitschriftengutachter müsste das selbst tun; mehrere notwendige Zwischenbehauptungen stehen nicht im Text.
2. Die Einordnung in die Literatur ist unvollständig: Der Vollrangfall ist im Kern Schönemanns lineare Lösung, und der Zusammenhang mit der Quadrik-Bedingung von Bolker–Roth und Whiteley wird nicht genannt.
3. Die formale Verifikation deckt den Hauptsatz nicht ab (nur den Fall zweier Defekte eins in normalisierter Form und einen abstrakten Hilfssatz).

Als Arbeitsentwurf für certXiv mit der dort üblichen klaren Abgrenzung des verifizierten Teils wäre die Arbeit mit kleineren Korrekturen vertretbar.

Bei der Prüfung haben sich drei Verschärfungen ergeben, die den wissenschaftlichen Wert deutlich erhöhen würden (Abschnitt 9): Der Körper `K` ist stets **total reell**; umgekehrt tritt (Beweisskizze, zwei exakt nachgerechnete Beispiele) jeder total reelle Zahlkörper vom Grad höchstens `r+1` auf; und die Voraussetzung „ein Defekt gleich eins“ ist als Endlichkeitskriterium scharf, weil beim Profil (2,2) bereits transzendente Körper vorkommen (Dixon-Mechanismus zweiter Art).

---

## B. Mathematische Korrektheit

| Aussage | Ort | Einstufung |
|---|---|---|
| Rationale Koordinatennormalisierung, gepaarte Gram-Darstellung | §2, Abs. 1–2 | Korrekt |
| Rangzählung `ρ(A)−1`, `ρ(B)−1`, auch für unendliche Mengen | §2, Abs. 2 | Korrekt |
| Vollrang auf einer Seite ⇒ `K = ℚ` | Satz 1, §2 | Korrekt (im Kern bekannt, siehe D) |
| Rationale affine Gerade, `G₁ ≠ 0`, `K = ℚ(t)` | §2, Abs. 2 | Korrekt, knapp begründet |
| Gradschranke `r+1` (Adjunkte, Konvexität von `f_y`) | §2 „dimension bound“ | Korrekt |
| Schranke `1+δ(B)` über `tW ⊆ W` | §2 „second rank bound“ | Korrekt, aber unzureichend ausgeführt |
| Schärfe für alle `0 ≤ δ(B) ≤ N−r−1` | §3 | Korrekt, knapp begründet |
| Fünf-Punkte-Kriterium in der Ebene | nach Satz 1 | Korrekt, zu knapp |
| Satz 2 (Sechsecke, 7/13/17, unendlich viele Körper) | §4 | Korrekt |
| Keine drei Punkte kollinear | §4 „small example“ | Korrekt |
| Satz 3 (kubisches Beispiel, Ränge (5,4)) | §5 | Korrekt |
| Zweiter Beweis für Defekte (1,1) | §6 | Korrekt |

Als „Serious unresolved gap“ oder „False“ stufe ich nichts ein.

### B.1 Hauptsatz: Nachrechnung im Einzelnen

**Normalisierung.** Mit `a = a₀+Ux`, `b = b₀+Vy`, `w = b₀−a₀` ist
`‖a−b‖² = xᵀGx + yᵀVᵀVy + c − 2xᵀPy − 2xᵀUᵀw + 2yᵀVᵀw`. Die gemischte zweite Differenz liefert `−2xᵀPy`; an den Basispunkten ergibt das die Einträge von `P`, danach `xᵀP` und `Py` für beliebige Punkte. `P = UᵀV` ist invertierbar, also sind alle `x, y` rational. Nach `y ↦ Py` ist `V = U⁻ᵀ = UH`, und `U⁻¹w = Hd = e`. Die Kreuzbedingungen sind dann genau äquivalent zu: `x, y, c` rational, `xᵀGx − 2xᵀd ∈ ℚ` auf `X`, `yᵀHy + 2yᵀe ∈ ℚ` auf `Y`. Das stimmt.

**Ränge.** Beide Koordinatenmengen enthalten 0; die Zeile `(1,0,…,0)` erlaubt, die konstante Spalte abzuspalten, also Rang `= ρ − 1`. `ρ` ist affin invariant, und `x`, `y` sind affine Bilder von `A`, `B`. Für unendliche Mengen genügt eine endliche Zeilenbasis, weil das System über `ℝ` lösbar ist. Korrekt.

**Gerade.** `G₁ = 0` hieße `xᵀd₁ = 0` auf dem aufspannenden `X`, also `d₁ = 0`. `K ⊆ ℚ(t)`, weil `G, d, H = G⁻¹` Einträge in `ℚ(t)` haben. `t ∈ K`, weil `X` den Ursprung und die Basisvektoren enthält: `G_ii` und `(e_i−e_j)ᵀG(e_i−e_j)` sind interne Quadrate. Der Fall „`(G,d)` rational, also `K = ℚ`“ wird im Text nur implizit erledigt.

**Gradschranke `r+1`.** `f_y(t) = (d+y)ᵀH(d+y) = c + 2yᵀe + yᵀHy = ‖b−a₀‖²`, denn `dᵀHd = wᵀU(UᵀU)⁻¹Uᵀw = c`. Die Formel `f_y'' = 2(d₁−G₁z_y)ᵀG(u)⁻¹(d₁−G₁z_y)` habe ich über `f = zᵀGz`, `z' = G⁻¹(d₁−G₁z)`, `f' = 2d₁ᵀz − zᵀG₁z` nachgerechnet. Konstanz aller `f_y` gäbe `G₁H(y−y') = 0` für alle `y, y' ∈ Y`, also `G₁ = 0`. Korrekt.

**Zweite Schranke.** Siehe Abschnitt 2 unten.

### B.2 Gegenbeispielsuche in Dimension 2, 3, 4

Eine Zufallssuche ist hier strukturell wenig aussagekräftig: Zu vorgegebenem Büschel und algebraischem `t` vom Grad `m` liegen die zulässigen rationalen `y` auf `m−1` rationalen Quadriken (den Koeffizienten von `t¹,…,t^{m−1}` in `f_y(t)`). Generisch hat dieser Schnitt keine aufspannende rationale Punktmenge. Ich habe deshalb gezielt gesucht, wo die Schranke am ehesten brechen könnte:

- `r = 2`, `t` kubisch: Ein Gegenbeispiel bräuchte fünf rationale Punkte vom Rang 5 im Schnitt zweier Kegelschnitte, also proportionale Kegelschnitte. Genau das schließt `W = ℚ(t)` aus (siehe 2.4).
- Ausgedünnte Zeichenwürfel für `k ≤ 5` (alle erreichbaren Ränge von `k+1` bis `N−k`): keine Verletzung, alle Kreuzquadrate rational, Grad exakt `k+1`.
- Produkte mit `{0,1,2}^{r−k}` für `1 ≤ k ≤ 3`, `r ≤ 4`: Defekte exakt `(1,k)`.

Ein Gegenbeispiel habe ich nicht gefunden, und der Beweis lässt nach meiner Prüfung auch keines zu. Die numerischen Kontrollen sind Regressionstests, kein Beweis.

---

## 2. Spezialisierungsargument (kritische Prüfung)

Ergebnis: **Das Argument ist korrekt.** Im Einzelnen:

**2.1 Dimensionen.** `W ⊂ ℝ` ist endlichdimensional über `ℚ` mit `dim W ≤ 1+δ(B)`, weil `(H,e)` in einem rationalen affinen Raum der Dimension `N−1−(ρ(B)−1) = δ(B)` liegt. Multiplikation mit `t−u ≠ 0` ist injektiv, also `dim (t−u)W = dim W`. Ist `(t−u)W = W`, so folgt `tW ⊆ W + uW = W`. Unter der Widerspruchsannahme sind die Räume also verschieden und gleich groß, somit `W ⊄ (t−u)W`.

**2.2 Existenz von `L`.** Wähle `v₀ ∈ W ∖ (t−u)W`. Auf dem endlichdimensionalen Raum `W + tW = W + (t−u)W` gibt es ein `ℚ`-lineares `L` mit `L|_{(t−u)W} = 0` und `L(v₀) ≠ 0`. Der Definitionsbereich `W + tW` genügt, denn `L` wird nur auf Elemente der Form `v` und `tv` mit `v ∈ W` angewandt. Aus `L((t−u)v) = 0` folgt `L(tv) = uL(v)`.

**2.3 Anwendung auf die Matrixidentitäten.** Hier lag der naheliegende Verdacht, Linearität werde als Multiplikativität benutzt. Das ist nicht der Fall:

- `(G₀+tG₁)H = I`, eintragsweise: `Σ_k (G₀)_{ik}H_{kj} + t·Σ_k (G₁)_{ik}H_{kj} = δ_{ij}`. Der erste Summand liegt in `W`, der zweite ist `t` mal ein Element von `W`. Also `G₀L(H) + uG₁L(H) = L(1)I`.
- `(G₀+tG₁)e = d₀ + t·d₁`: rechts stehen `d₀·1 ∈ W` und `t·(d₁·1) ∈ tW`, also `G(u)L(e) = L(1)d(u)`.
- `(d₀+y+t·d₁)ᵀz_y(t) = c_y` mit `z_y(t) = e+Hy ∈ Wʳ`: ergibt `(d(u)+y)ᵀL(z_y(t)) = L(1)c_y`.

Alle Produkte haben die Form „rationale Zahl oder `t` mal rationale Zahl“ mal „Element von `W`“. Produkte zweier Elemente von `W` treten nicht auf.

**2.4 Normierung.** `L(1) = 0` gäbe `G(u)L(H) = 0` und `G(u)L(e) = 0`; da `G(u)` invertierbar ist, verschwände `L` auf den Erzeugern von `W`. Also `L(1) ≠ 0`, und Skalieren ist erlaubt. Dann `L(H) = G(u)⁻¹`, `L(e) = G(u)⁻¹d(u)`, `L(z_y(t)) = z_y(u)` und `f_y(u) = c_y`.

**2.5 Übergang zu Polynomidentitäten.** `Φ_y(u) = (d(u)+y)ᵀ adj G(u) (d(u)+y) − c_y det G(u)` ist ein rationales Polynom vom Grad `≤ r+1` und verschwände an unendlich vielen rationalen `u`, wäre also null, für jedes `y ∈ Y`. Das widerspricht der Konvexitätsaussage.

**2.6 Schluss.** `tW ⊆ W` und `1 ∈ W` geben `ℚ[t] ⊆ W`; weil `t` nach der ersten Schranke algebraisch ist, gilt `ℚ[t] = ℚ(t) = K`. Diesen letzten Satz lässt der Text aus. (Das Lean-Lemma `specialization` braucht die Algebraizität nicht vorab; es erhält die Invertierbarkeit aus der Endlichdimensionalität von `W`.)

**Zirkularität, Körperannahmen, singuläre Spezialisierungen.** Keine Zirkularität: `Φ_y ≢ 0` wird vorher und unabhängig von `W` bewiesen. `G(u)` muss nur invertierbar sein; positive Definitheit wird allein für `Φ_y ≢ 0` gebraucht. Singuläre `u` (endlich viele) sind durch die Intervallwahl ausgeschlossen.

**Vereinfachung (empfohlen).** Der Widerspruchsbeweis über ein ganzes Intervall ist unnötig. Direkt gilt:

> Sei `u ∈ ℚ` mit `det G(u) ≠ 0` und `Φ_y(u) ≠ 0` für ein `y ∈ Y` (alle bis auf endlich viele `u`). Dann ist `W ⊆ (t−u)W`.

Beweis: Andernfalls existiert `L` wie in 2.2, und 2.3–2.4 liefern `f_y(u) = c_y` für alle `y`, also `Φ_y(u) = 0`. Aus der Inklusion folgt per Dimension Gleichheit, also `tW ⊆ W`. Genau diese Ein-Punkt-Form formalisiert `DistanceFields.specialization`; der Text sollte sie übernehmen, damit Papier und Lean dieselbe Aussage tragen.

**Duale Lesart (zur Exposition).** Schreibt man `f_y(t) = Σ_{j<m} q_j(y) t^j` mit rationalen Polynomen `q_j` vom Grad `≤ 2` und `m = [ℚ(t):ℚ]`, so liegt `Y` auf den Quadriken `q₁ = … = q_{m−1} = 0`. Die Aussage `W = ℚ(t)` ist äquivalent zur linearen Unabhängigkeit von `q₁,…,q_{m−1}`, und daraus folgt `δ(B) ≥ m−1` unmittelbar. Das macht sichtbar, *warum* der zweite Defekt den Grad begrenzt.

**Alternativer Beweis.** Einen wirklich anderen Beweis von `W = ℚ(t)` habe ich nicht gefunden. Der naheliegende Versuch über die Einbettungen `σ_i` von `ℚ(t)` (lineare Abhängigkeit der Punkte `(1, G(t_i)⁻¹, G(t_i)⁻¹d(t_i))`) führt auf eine Spezialisierung „bei `u = ∞`“, die für sich genommen keinen Widerspruch ergibt. Für die *erste* Schranke gibt es dagegen einen kürzeren und stärkeren Beweis, siehe 9.1.

---

## 3. Schärfe in beliebiger Dimension

Ergebnis: **Die Schärfebehauptung stimmt für jedes Paar `(r, δ(B))` mit `r ≥ 2`, `0 ≤ δ(B) ≤ N−r−1` und `δ(A) = 1`.**

- **Primzahlen.** `p ≡ 1 mod 8·∏(ungerade Primzahlen ≤ k)` existiert nach Dirichlet; `p > k` folgt automatisch. Für ungerade Primzahlen `q ≤ k` ist `(q/p) = (p/q) = 1` wegen `p ≡ 1 mod 4`; `2` und `−1` sind Quadrate wegen `p ≡ 1 mod 8`. Also ist jede ganze Zahl `n ≠ 0` mit `|n| ≤ k` ein Quadrat modulo `p`.
- **Gewichte.** Die rechte Seite `(−i)^{k+1}/∏_{j≠i}(j−i)` ist ein Produkt solcher Zahlen und ihrer Inversen, also ein von null verschiedenes Quadrat. Die `w_i` lassen sich unabhängig voneinander wählen.
- **Interpolation.** `F(−i) = w_i²∏_{j≠i}(j−i) ≡ (−i)^{k+1}`. Der Koeffizient von `T^k` in `F` ist `Σi − C ≡ 0`. Also hat `F − T^{k+1}` modulo `p` Grad `≤ k−1` und `k` verschiedene Nullstellen (`p > k`), ist somit null.
- **Konstanter Term.** `F(0) = k!(Σw_i²/i − C)`. `C ↦ C+p` ändert `F(0)` um `−p·k!` mit `p ∤ k!`; höchstens eine der beiden Wahlen hat `p² | F(0)`. Beide erfüllen weiter `C ≡ Σi` und `C > Σw_i²/i`.
- **Irreduzibilität, positive Nullstelle.** Eisenstein; `F(0) < 0 < F(C)`.
- **Geometrie.** `‖Dx − D⁻¹v‖² = Σ(t+i)x_i² − 2xᵀv + Σw_i²/(t+i) = C + Σ i·x_i² − 2xᵀv` wegen `‖x‖ = 1` und `t + Σw_i²/(t+i) = C`. Interne Quadrate liegen in `ℚ(t)`; `4(t+1)` erzeugt `ℚ(t)`. Grad exakt `k+1`.
- **Ränge.** Sphärenstichprobe: `±e_i` erzwingen verschwindenden Linearteil und `a_ii = −c`; `(3e_i+4e_j)/5` erzwingt `a_ij·12/25 = 0`. Defekt 1, und die Punktzahl `2k + k(k−1)/2 = N_k − 1` passt. Zeichenwürfel: modulo `v_i² = w_i²` bleiben `1, v_i, v_iv_j`, als Charaktere linear unabhängig; Defekt `k`.
- **Produkte.** Für festes `s` verschwindet ein Polynom vom Grad `≤ 2` in den freien Variablen auf `{0,1,2}^{r−k}`, ist also null in `z`. Die affinen Koeffizienten `ℓ_m(s)` verschwinden auf dem affin aufspannenden `S`, die konstanten `c_{mn}` sind null. Defekt bleibt erhalten; Kreuzquadrate ändern sich um das rationale `‖z−z'‖²`.
- **Ausdünnen.** Für `δ(B) > r`: Teilmenge des Zeichenwürfels in `ℝʳ`, die eine affine Basis enthält; jeder Rang von `r+1` bis `N−r` ist durch schrittweises Hinzufügen unabhängiger Zeilen erreichbar. `A` bleibt unverändert und erzeugt `K`.

**Randfälle.**

- `k = 1`: `p = 17`, `w₁² ≡ 1`, `F = (T−C)(T+1) + w₁²`, `F − T² = (1−C)T + (w₁²−C) ≡ 0`. In `ℝ¹` haben beide Mengen zwei Punkte und Defekt 1; für `r ≥ 2` liefert das Produkt die Defekte `(1,1)`. In Ordnung.
- `k = r`: keine freien Koordinaten, direkt. In Ordnung.
- `δ(B) = 0`: rationale Sphärenstichprobe und rationales Vollgitter, `K = ℚ`. Trivial richtig.

**Anmerkung.** Die Eisenstein-Konstruktion ist korrekt, aber für die Schärfe schwerer als nötig. Mit der Beobachtung aus 9.2 kann man ein beliebiges total reelles irreduzibles `F` vorgeben und die Pole passend wählen; Dirichlet und Reziprozität entfallen dann.

---

## 4. Sechseck-Konstruktion

Unabhängig nachgerechnet in `ℚ(√3, √9361)` (`checks/indep.py`):

- Alle 36 Kreuzquadrate sind 49, 169 oder 289, je zwölfmal. ✔
- Alle 30 internen Quadrate (ungeordnete Paare, 15 je Sechseck) sind irrational und liegen in `ℚ(√9361)`. ✔
- `Δ = 169² − 4·120²/3 = 9361 = 11·23·37`, quadratfrei, `96² < 9361 < 97²`. `K = ℚ(√9361)`. ✔
- Beide Auswertungsränge sind 5 (sechs Punkte auf einem Kreis, keine vier kollinear). ✔
- Keine drei der zwölf Punkte sind kollinear: Der Beweis im Text ist richtig (Durchmesser verfehlen das gedrehte Sechseck; sonst folgte `R²/r² ∈ ℚ`, mit `R²+r² ∈ ℚ` also `R² ∈ ℚ`). Zusätzlich numerisch mit 60 Stellen bestätigt (kleinste Determinante ≈ 3,36). ✔

**Unendliche Familie.** `3Δ = (n²−4n+1)(n²+4n+1)(3n²−1)(n²−3)` gilt als Identität in `ℤ[n]` (exakt ausmultipliziert). Das Argument über `g = n²−4n+1` ist korrekt: `g(m) ≡ g(0) = 1` modulo jeder ausgeschlossenen Primzahl, also ist jeder Primteiler `p` von `g(m)` neu; wegen `p ∤ disc g = 12` hat genau ein Lift modulo `p²` die Bewertung `≥ 2`; die übrigen Faktoren bleiben Einheiten, weil `p` keine Resultante teilt; `p ≠ 3`. Also `v_p(Δ) = 1`. Für `n = 4,…,59` treten bereits 56 verschiedene quadratfreie Klassen auf.

Kleinigkeiten: `n ≥ 4` würde genügen; `Δ ∈ ℤ` (weil `3 | n(n²−1)`) sollte gesagt werden; „nonsquare“ meint „kein Quadrat in `ℚ`“.

**Literatur.** Die Tripel `(n²−2n−1, n²+1, n²+2n−1)` sind die klassische Parametrisierung dreier Quadrate in arithmetischer Folge. Die Sechseck-Konfiguration selbst habe ich in zwei gezielten Suchen nicht gefunden; das belegt keine Neuheit. Die Konstruktion ist elementar (Kosinussatz und ein quadratisches Gleichungssystem für `R², r²`) und könnte in der Literatur über ganzzahlige Punktmengen oder ganzzahlige Zeichnungen von `K_{m,n}` unter anderem Namen stehen.

---

## 5. Kubisches Hindernis

- `p(t) = t³−3t²−2t+1`: `p(±1) ≠ 0`, also irreduzibel; `p(3) = −5`, `p(4) = 9`. ✔
- `t+2+1/t+1/(t+1) = 6 ⇔ (t−4)t(t+1) + 2t + 1 = 0 ⇔ p(t) = 0`. ✔
- Kreuzquadrat `= 6 + 2u + y² − 2x(1+u) − 2y(1+v)`, in `ℚ[T]/(p)` für acht Kreispunkte und alle vier `(u,v)` exakt bestätigt, alle Werte positiv. ✔
- Ränge (5,4), `4t ∈ K`, also `K = ℚ(t)` kubisch. ✔
- Diskriminante 257 > 0: Der Körper ist total reell (vgl. 9.1).

**Quadrate gegen Abstände.** Der Text hält die Unterscheidung durchgehend sauber: §3 und §5 beanspruchen nur rationale Quadrate, §4 ganzzahlige Abstände; der Absatz „Sharpness for distances“ benennt die Lücke. Der Titel von Satz 3 („sharp … even when the second rank is four“) ist allerdings schief: Rang vier ist gerade der Fall `δ(B) = 2`, in dem Satz 1 die Schranke 3 erlaubt; Satz 3 ist das Beispiel `k = r = 2` aus §3 und kein zusätzliches Ergebnis.

**Neu (Gutachter).** Im konkreten Beispiel aus §5 kann **kein einziger** Kreuzabstand rational sein. Mit `m = p/q` als Kreisparameter sind die vier Zähler der Kreuzquadrate für kein primitives `(p,q)` ein Quadrat modulo 16 (vollständige Restklassenprüfung). Eine Suche über 194 711 Kreispunkte fand entsprechend keinen Treffer. Die offene Frage nach einem kubischen Beispiel mit rationalen Kreuzabständen verlangt also eine andere Familie; dieses Beispiel ist 2-adisch ausgeschlossen.

---

## 6. Neuheit und Stand der Literatur

### Relevante Arbeiten

1. **P. H. Schönemann**, *On metric multidimensional unfolding*, Psychometrika 35 (1970), 349–366. DOI [10.1007/BF02310794](https://doi.org/10.1007/BF02310794). Löst das Unfolding-Problem algebraisch; die Lösung benutzt nur lineare Gleichungen in den Unbekannten, die hier `(G,d)` heißen. *Vergleich:* Sind die linearen Gleichungen eindeutig lösbar (hier: voller Auswertungsrang), dann ist die Rekonstruktion rational in den Kreuzquadraten. Das ist Ergebnis A. Satznummern konnte ich nicht prüfen (Volltext lag nicht vor).
2. **E. M. Gold**, *Metric unfolding: data requirement for unique solution & clarification of Schönemann's algorithm*, Psychometrika 38 (1973), 555–569. DOI [10.1007/BF02291494](https://doi.org/10.1007/BF02291494). Stellt klar, dass Schönemann nur den linearen Teil der Gleichungen benutzt, und diskutiert die nötige Datenmenge. *Vergleich:* Der nichtlineare Rest ist genau das, was die vorliegende Arbeit im Defekt-eins-Fall arithmetisch auswertet. Fehlt im Literaturverzeichnis.
3. **E. D. Bolker, B. Roth**, *When is a bipartite graph a rigid framework?*, Pacific J. Math. 90 (1980), 27–44. [msp.org/pjm/1980/90-1/p04.xhtml](https://msp.org/pjm/1980/90-1/p04.xhtml). Bestimmt die Dimension des Spannungsraums aller Realisierungen von `K_{m,n}` in `ℝᵈ`; Abweichungen vom generischen Verhalten kommen von Quadriken durch die Punkte.
4. **W. Whiteley**, *Infinitesimal motions of a bipartite framework*, Pacific J. Math. 110 (1984), 233–255. Nichttriviale infinitesimale Bewegungen entsprechen im Wesentlichen einer Quadrik durch alle Gelenke. *Vergleich zu 3 und 4:* Bei `δ(A) = 1` und `B` nicht auf der Quadrik von `A` ist das Gerüst infinitesimal starr; dann ist die Realisierung isoliert und `K` algebraisch. Die Algebraizität ist in diesem Fall also eine Folgerung aus Bekanntem. Neu wären die explizite Gradschranke, die Abhängigkeit von `δ(B)` und die Gültigkeit auch dann, wenn `B` auf der Quadrik liegt. Die genauen Voraussetzungen in den Originalarbeiten habe ich nicht verifiziert.
5. **R. Connelly, S. J. Gortler**, *Universal rigidity of complete bipartite graphs*, Discrete Comput. Geom. 57 (2017), 281–304. arXiv [1502.02278](https://arxiv.org/abs/1502.02278). Quadrik-Trennung als Kriterium für universelle Starrheit. Bereits zitiert; keine arithmetische Aussage.
6. **R. Connelly, S. J. Gortler, L. Theran**, *Global rigidity of complete bipartite graphs*, arXiv [2105.01389](https://arxiv.org/abs/2105.01389). Generische globale Starrheit von `K_{m,n}` ab `m+n ≥ C(d+2,2)+1`. *Vergleich:* generisch, hier nichtgenerisch; sollte zitiert werden.
7. **H. Maehara, N. Tokushige**, *When does a planar bipartite framework admit a continuous deformation?*, Theoret. Comput. Sci. 263 (2001), 345–354; dazu Dixon (1899) und Bottema für `K_{4,4}`. *Vergleich:* Der Dixon-Mechanismus zweiter Art (zwei Rechtecke mit gemeinsamen Symmetrieachsen) hat das Profil (2,2) und liefert die Notwendigkeit der Defekt-eins-Voraussetzung (9.3).
8. **B. Jackson, J. C. Owen**, *Radically solvable graphs*, arXiv [1207.1580](https://arxiv.org/abs/1207.1580); **J. C. Owen, S. C. Power**, Trans. Amer. Math. Soc. 359 (2007), 2269–2303. Körpererweiterungen, die von Koordinaten generischer starrer Gerüste über dem Körper der Kantenquadrate erzeugt werden. *Vergleich:* Die nächstliegende „arithmetische Starrheitstheorie“; behandelt generische Gerüste und Auflösbarkeit, nicht Gradschranken für nichtgenerische bipartite Konfigurationen.
9. **A. Kemnitz, H. Harborth**, *Plane integral drawings of planar graphs*, Discrete Math. 236 (2001), 191–195. Umfeld für F (ganzzahlige Kantenlängen); keine Aussage zu `K_{6,6}`.

### Einstufung A–I

| | Ergebnis | Einstufung |
|---|---|---|
| A | Vollrang ⇒ `K = ℚ` | **Bekannt im Kern** (Schönemann 1970). Unmittelbares Korollar der linearen Lösung; als eigenes Ergebnis nicht beanspruchbar. |
| B | Defekte (1,1) ⇒ `[K:ℚ] ≤ 2` | Keine Quelle gefunden. Vermutlich neu; elementar. |
| C | `δ(A)=1` ⇒ `[K:ℚ] ≤ r+1` | Keine Quelle gefunden. Algebraizität folgt (wenn `B` nicht auf der Quadrik liegt) aus Bolker–Roth/Whiteley; die Schranke `r+1` vermutlich neu. |
| D | `[K:ℚ] ≤ 1+min{r,δ(B)}` | Keine Quelle gefunden. **Stärkster Neuheitsanspruch.** |
| E | Schärfe in jeder Dimension | Neue Konstruktion, soweit ich sehe. Technisch Sekulargleichung plus Eisenstein. |
| F | Sechsecke 7/13/17 | Neues Beispiel, soweit gefunden; elementar, Priorität unsicher. |
| G | Unendlich viele quadratische Körper | Neues Beispiel; Routineargument. |
| H | Kubisches Beispiel | Spezialfall von E (`k=r=2`); kein eigenständiges Ergebnis. |
| I | Lean-Formalisierung | Neu als Artefakt; deckt B (normalisiert), einen Hilfssatz zu D und die Zahlenwerte von F ab. |

Fehlende Fundstellen sind kein Neuheitsbeweis. Vor einer Einreichung sollten mindestens die Volltexte von Schönemann, Gold, Bolker–Roth und Whiteley gelesen werden, und eine Anfrage bei jemandem aus der Starrheitstheorie (etwa aus dem Umfeld von Connelly, Gortler, Theran oder Jackson) wäre angebracht.

---

## 7. Lean-4-Audit

**Befund der Ausführung.** Neu gebaut mit Lean 4.34.1 und Mathlib `d13f23b` (27 s für das Modul). Die Mathlib-Oleans stammen aus einem lokalen Cache eines anderen Projekts mit identischem `lake-manifest`; es war kein frischer Download. Die elf Axiomberichte stimmen zeichengleich mit `logs/replay.log` überein (`propext`, `Classical.choice`, `Quot.sound`; `Hexagons.data` nur `propext`). `leanchecker` läuft durch. Kein `sorry`, `admit`, eigenes `axiom`, `unsafe`, `native_decide` oder `implemented_by` in der Quelle.

**Vakuität und versteckte Annahmen.**

- `two_sided`: Die Hypothesen sind erfüllbar (jede echte Konfiguration mit Defekten ≤ 1 erfüllt sie) und keine ist zur Konklusion äquivalent. `dual` und `norm` sind die Identitäten `Gz = d+y` und `zᵀGz = J(y)` aus der Normalisierung; sie werden angenommen, nicht hergeleitet. `H.M = F.M⁻¹` wird nicht verlangt, die Aussage ist also etwas allgemeiner als nötig.
- `DefectOne` bedeutet „Defekt höchstens eins“ (so steht es im README). Die Konstante muss nicht eigens gefordert werden: Jede Auswertung ist „Konstante plus Kombination der übrigen Koeffizienten“, also liegt das Konstantenfunktional im Spann, sobald die Menge nicht leer ist. Die Einschränkung „for sets containing zero“ in §6 ist deshalb unnötig.
- Das Zertifikat `DefectOne` folgt aus der geometrischen Rangvoraussetzung nur über das im Text skizzierte Argument (rationalen Punkt hinzufügen, Gauß-Elimination über `ℚ`). Dieser Schritt ist nicht formalisiert.
- `specialization` formalisiert den **leichten** abstrakten Teil: aus der Hypothese `kill` folgt `ℚ(t) ⊆ W`. Der schwierige Teil, nämlich dass `kill` in der geometrischen Situation gilt (2.3–2.5), ist Hypothese. Paper und README sagen das korrekt.
- `Hexagons`: Die Koordinaten `(a·p₁/2, a·p₂·√3/2)` beschreiben tatsächlich zwei um 30° gedrehte konzentrische reguläre Sechsecke mit Radien `R` und `√3·U`, `3U² = (169−√9361)/2`. Bewiesen sind die Disjunktion 49/169/289 und die Irrationalität der internen Quadrate. Nicht bewiesen: dass jeder Wert vorkommt, der erzeugte Körper, die Ränge, die Nichtkollinearität. Es gibt keine Instanz von `two_sided` auf den Sechsecken; die beiden Teile der Datei sind unverbunden.

**Korrespondenztabelle.**

| Aussage im Text | Lean | Abdeckung |
|---|---|---|
| Satz 1, Normalisierung (§2 Abs. 1) | – | keine |
| Satz 1, Vollrang ⇒ `K=ℚ` | `collapse` (nur Teilschritt) | indirekt, normalisiert |
| Satz 1, Gerade und `K=ℚ(t)` | `interpolate` | Gerade aus Zertifikat; `t ∈ K` nicht |
| Satz 1, Schranke `r+1` | – | keine |
| Satz 1, `tW ⊆ W` ⇒ Schranke | `specialization` | nur abstrakter Schluss |
| Satz 1, Herleitung von `kill` | – | keine |
| Satz 1, Schärfe (§3) | – | keine |
| §6, Defekte (1,1) ⇒ Grad ≤ 2 | `moments`, `gram_bound`, `normalized`, `two_sided` | vollständig ab Normalform |
| Satz 2, Kreuzquadrate 7/13/17 | `Hexagons.cross` | Werte, nicht Vielfachheiten |
| Satz 2, interne Irrationalität | `Hexagons.internal` | vollständig für das Beispiel |
| Satz 2, `K=ℚ(√9361)`, Ränge, Kollinearität | – | keine |
| Satz 2, unendliche Familie | – | keine |
| Satz 3 | – | keine |

**Verbleibende Arbeit für eine durchgehende Formalisierung von Satz 1.**

1. Definitionen von `δ`, `K` und den Voraussetzungen für Punktmengen in `EuclideanSpace ℝ (Fin r)`.
2. Normalisierungslemma: Koordinaten rational, `V = U⁻ᵀ`, die beiden quadratischen Systeme.
3. Rationale affine Lösungsgerade aus `δ(A) = 1` (lineare Algebra über `ℚ` gegen `ℝ`).
4. `Φ_y` als Determinante der geränderten Matrix, Grad `≤ r+1`, `Φ_y ≢ 0` für ein `y`.
5. Herleitung von `kill` an einem guten rationalen `u`.
6. Zusammensetzen mit `specialization` und `Polynomial`-Gradschranke.

Zielaussagen, typgeprüft gegen dieselbe Mathlib-Version (`checks/Suggest.lean`, Beweise offen):

```lean
import Mathlib
open IntermediateField
namespace Review015
variable {r : ℕ}

/-- Polynomials of total degree at most two vanishing on `S`. -/
def vanishing (S : Set (EuclideanSpace ℝ (Fin r))) : Submodule ℝ (MvPolynomial (Fin r) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin r) ℝ 2 ⊓
    ⨅ x ∈ S, LinearMap.ker
      ((MvPolynomial.aeval (fun i => x i)).toLinearMap : MvPolynomial (Fin r) ℝ →ₗ[ℝ] ℝ)

noncomputable def defect (S : Set (EuclideanSpace ℝ (Fin r))) : ℕ :=
  Module.finrank ℝ (vanishing S)

def distField (S : Set (EuclideanSpace ℝ (Fin r))) : IntermediateField ℚ ℝ :=
  adjoin ℚ {d | ∃ p ∈ S, ∃ q ∈ S, d = dist p q ^ 2}

theorem main_bound (hr : 2 ≤ r) (A B : Set (EuclideanSpace ℝ (Fin r)))
    (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, dist a b ^ 2 = q)
    (h1 : defect A = 1) :
    FiniteDimensional ℚ (distField (A ∪ B)) ∧
      Module.finrank ℚ (distField (A ∪ B)) ≤ 1 + min r (defect B) := by
  sorry

/-- Bridge for step 4 and for total realness (Section 9.1 of the review). -/
theorem pencil_real_rooted {n : ℕ} (M₀ M₁ : Matrix (Fin n) (Fin n) ℝ)
    (h₀ : M₀.IsSymm) (h₁ : M₁.IsSymm) (t : ℝ) (psd : (M₀ + t • M₁).PosSemidef)
    (z : ℂ) (hz : ((M₀.map (algebraMap ℝ ℂ)) + z • (M₁.map (algebraMap ℝ ℂ))).det = 0)
    (nz : ∃ u : ℝ, (M₀ + u • M₁).det ≠ 0) : z.im = 0 := by
  sorry
end Review015
```

Außerdem sinnvoll: eine Instanz `example` von `two_sided` auf den Sechsecken, damit die Erfüllbarkeit der Hypothesen maschinell belegt ist, und `Hexagons.count` für die Vielfachheiten 12/12/12.

---

## 8. Rechnerische Prüfung

**Skripte des Repositorys.** Beide laufen fehlerfrei und reproduzieren `logs/replay.log` zeilengleich. Exakte Arithmetik (`Fraction`) durchgehend; `-O` wird abgefangen.

Abweichungen zwischen Skript und Text (keine Fehler, aber zu dokumentieren oder zu schließen):

| Nr. | Ort | Befund |
|---|---|---|
| 1 | `sharp.py`, Produktschleife | Als freier Block dient „Ursprung, ±Achsen, Paarsummen“, nicht `{0,1,2}^{r−k}` wie in §3; es wird auch nicht das volle Produkt gebildet. Die im Text behauptete Menge wird nicht getestet. |
| 2 | `sharp.py`, Zeichenwürfel | Nur Muster vom Hamming-Gewicht ≤ 2, im Produktteil unskaliert (`±1`). Ausreichend für den Rang, aber nicht die Menge aus §3. |
| 3 | `sharp.py` | Die Geometrie wird nicht geprüft: weder Rationalität der Kreuzquadrate noch der Grad von `K`. Geprüft werden nur Eisenstein-Bedingungen und Ränge. |
| 4 | `sharp.py` | Das Ausdünnen (`δ(B) > r`) wird nicht getestet. |
| 5 | `hexagons.py` | Keine Prüfung der Nichtkollinearität; `rank(Y+[Y[0],Y[0]])` füllt auf sechs Zeilen auf, weil `rank` fest sechs Zeilen annimmt. |
| 6 | `hexagons.py` | Für die Familie wird nur die Faktorisierung geprüft, nicht dass `Δ` kein Quadrat ist. |

**Eigene Kontrollen** (`checks/indep.py`, `checks/extra.py`, zusammen unter fünf Sekunden): Sechsecke in `ℚ(√3,√9361)`; Kollinearität; Polynomidentität für `3Δ`; kubisches Beispiel in `ℚ[T]/(p)`; Eisenstein-Konstruktion für `k = 1,…,5` **einschließlich** aller Kreuzquadrate im Zahlkörper, der Defekte und aller Ausdünnungsränge; Produkte mit dem tatsächlichen `{0,1,2}^{r−k}`; Sturm-Ketten für `k ≤ 8`.

Eine Diskrepanz zwischen Rechnung und mathematischen Behauptungen habe ich nicht gefunden.

---

## 9. Forschungspotenzial

### Bewiesen (Gutachter; vor Aufnahme unabhängig nachprüfen)

**9.1 `K` ist total reell.** Für `y ∈ Y` gilt
`Φ_y(u) = −det M_y(u)`, `M_y(u) = [[G(u), d(u)+y], [(d(u)+y)ᵀ, c_y]] = M₀ + uM₁`
mit rationalen symmetrischen `M₀, M₁`. `M_y(t)` ist die Gram-Matrix von `(u₁,…,u_r, b−a₀)`, also positiv semidefinit. Für `ε > 0` ist `S = M_y(t) + εE_{r+1,r+1}` positiv definit, und `det(S + (u−t)M₁) = det S · det(I + (u−t)S^{−1/2}M₁S^{−1/2})` hat nur reelle Nullstellen. Für `ε → 0` konvergieren die Koeffizienten gegen die von `−Φ_y`; ist `Φ_y ≢ 0`, so sind nach Hurwitz alle Nullstellen reell. Das Minimalpolynom von `t` teilt ein solches `Φ_y`. Also sind alle Konjugierten von `t` reell, und `K = ℚ(t)` ist total reell.

Folgen: Die Gradschranke `r+1` fällt nebenbei ab. Körper wie `ℚ(∛2)` können nie auftreten. Das beantwortet die Frage nach Einschränkungen an die Zahlkörper zur Hälfte.

**9.2 Umkehrung (Beweisskizze, zwei exakte Beispiele).** Sei `F` das Minimalpolynom eines total reellen `θ` vom Grad `k+1 ≤ r+1` mit Nullstellen `θ₀ > θ₁ > … > θ_k`. Wähle rationale `a_i` mit `−a_i ∈ (θ_{i+1}, θ_i)` für `i < k` und `−a_k < θ_k`. Dann sind die Residuen `ρ_i = F(−a_i)/∏_{j≠i}(a_j−a_i)` positiv, und `t + Σρ_i/(t+a_i) = C` mit `C = Σa_i − [T^k]F` für `t = θ₀`. Durch Wahl von `a₂` (bei `k = 1`: von `a₁` auf einem Kegelschnitt mit rationalem Punkt) lässt sich `ρ₁` zu einem rationalen Quadrat machen. Erste Punkte: `(√(t+a_i)·ξ_i/√ρ_i)` mit `ξ` rational auf dem Ellipsoid `Σξ_i²/ρ_i = 1` (rationaler Punkt `(√ρ₁,0,…,0)`, also dichte rationale Punkte); zweite Punkte: `(±√ρ_i/√(t+a_i))`. Kreuzquadrat `= C + Σa_iξ_i²/ρ_i − 2Σ±ξ_i ∈ ℚ`, Defekte `(1,k)`, `K = ℚ(θ)`.

Exakt nachgerechnet für `x³−3x+1` (zyklisch kubisch, `a = (0,4)`, `ρ = (1/4, 51/4)`) und `x⁴−4x²+2` (zyklisch quartisch, `a = (0,1,2)`, `ρ = (1,1,1)`).

Zusammen ergäbe das: *Bei `δ(A) = 1` in `ℝʳ` treten genau die total reellen Zahlkörper vom Grad `≤ r+1` auf.* Das wäre ein deutlich stärkerer und runderer Hauptsatz als die bloße Gradschranke. Die Skizze muss ausgeschrieben werden (insbesondere die Intervallwahl für `a₂` und der Fall `k = 1`).

**9.3 Kein Analogon für Defekte ≥ 2.** Dixon II: `A = (±a,±b)`, `B = (±c,±d)`. Alle Kreuzquadrate sind `a²+b²+c²+d² ∓ 2ac ∓ 2bd`. Fixiert man `ac = bd = 1` und `a²+b²+a⁻²+b⁻² = S` rational und groß, bleibt eine einparametrige Schar; `4a²` ist internes Quadrat und für alle bis auf abzählbar viele Parameter transzendent. Profil (2,2) in der Ebene; Produkte mit `{0,1,2}^{r−2}` übertragen das auf jedes `r`, Ausdünnen auf größere Defekte. In der Ebene ist `K` demnach genau dann für jede Konfiguration des Profils ein Zahlkörper, wenn `min{δ(A),δ(B)} ≤ 1`.

**9.4 Grundkörper.** Der Beweis von Satz 1 gilt wörtlich für jeden Teilkörper `k ⊆ ℝ` anstelle von `ℚ` (gebraucht werden nur unendlich viele `u ∈ k` in einem Intervall und positive Definitheit). Über nicht reellen Körpern versagt das Konvexitätsargument wegen isotroper Vektoren.

**9.5 Kubisches Beispiel und rationale Abstände.** 2-adisches Hindernis, siehe Abschnitt 5.

### Spekulativ

- **Gleichheitsfälle.** Aus dem Beweis: `[K:ℚ] − 1` ist die Dimension des Spanns der Quadriken `q₁,…,q_{m−1}` durch `Y`. Eine geometrische Klassifikation der Extremalfälle (etwa „`B` liegt im Basisort eines Büschels konfokaler Quadriken“) erscheint erreichbar.
- **Rationale Kreuzabstände, kubisch, Ränge (5,4).** Offen. Man braucht fünf Punkte auf einer Kurve hohen Geschlechts (vier simultane Quadratbedingungen), aber die Familie aus 9.2 hat viele freie Parameter. Eine gezielte Suche über `(a_i, ρ_i)` mit lokalen Vorfiltern wäre der nächste Schritt.
- **Galoisgruppe.** Welche Galoisgruppen treten für die normale Hülle auf? Nach 9.2 vermutlich alle, die total reell realisierbar sind.
- **Beide Defekte ≥ 2 mit Zusatzbedingungen.** Schranken unter der Annahme infinitesimaler Starrheit (also `A ∪ B` auf keiner gemeinsamen Quadrik) sind denkbar; der Grad wäre dann durch die Anzahl komplexer Realisierungen beschränkt.
- **Bezug zur Sieben-Anker-Frage aus 008.** Unberührt, wie der Text selbst sagt.

---

## C. Kritische Befunde

| Nr. | Schwere | Ort | Befund | Korrektur | Wirkung auf Hauptergebnis |
|---|---|---|---|---|---|
| C1 | Hoch (Darstellung) | §2, „second rank bound“ | Vier Schritte fehlen im Text: warum `W ⊄ (t−u)W`; warum `L` nur auf `v` und `tv` angewandt wird; dass `G(u)` invertierbar sein muss; der Schluss `ℚ[t] = ℚ(t) = K`. | Ein-Punkt-Fassung aus Abschnitt 2 übernehmen und ausschreiben. | Keine; Beweis ist richtig. |
| C2 | Hoch (Einordnung) | §1 „Context“, README | Ergebnis A wird als Teil von Satz 1 ohne Zuschreibung geführt; Gold, Bolker–Roth, Whiteley, Connelly–Gortler–Theran, Maehara–Tokushige, Jackson–Owen fehlen. | Zuschreibung und Vergleich wie in Abschnitt 6. | Neuheitsanspruch wird enger, bleibt für D bestehen. |
| C3 | Mittel | §6, README, Lean | Kein Lean-Satz über Punktmengen; `two_sided` und `Hexagons` unverbunden; `kill` unbewiesen. Der Titel des Repositorys („-lean“) lässt mehr erwarten. | Abdeckungstabelle aus Abschnitt 7 in die Arbeit; Zielaussagen ergänzen. | Keine mathematische. |
| C4 | Mittel | Satz 1 | Aussage unsymmetrisch formuliert; `K` total reell fehlt; Notwendigkeit der Defekt-eins-Annahme fehlt. | 9.1 und 9.3 aufnehmen; „by symmetry the same holds with `A` and `B` exchanged“. | Stärkt das Ergebnis. |
| C5 | Mittel | `sharp.py` | Skript testet andere Mengen als im Text (Tabelle in Abschnitt 8), Geometrie und Ausdünnen ungeprüft. | Tests aus `checks/indep.py` übernehmen. | Keine. |
| C6 | Gering | §4 | `r` bezeichnet zugleich Dimension und inneren Radius. | Radien in `R₁, R₂` oder `R, ϱ` umbenennen. | Keine. |
| C7 | Gering | Satz 3 | „even when the second rank is four“ ist irreführend; der Satz ist der Fall `k = r = 2` von §3. | Als Beispiel statt als Satz führen. | Keine. |
| C8 | Gering | nach Satz 1 | Fünf-Punkte-Kriterium in vier Sätzen; „direction class“ undefiniert. | Zwei Sätze mehr (Klassen = Geraden durch den gewählten Punkt; drei Paarungen, höchstens zwei schlecht). | Keine. |
| C9 | Gering | §2 | Fall „`(G,d)` rational“ nicht ausdrücklich abgeschlossen. | Ein Satz. | Keine. |
| C10 | Gering | §6 | „for sets containing zero“ unnötig (siehe Abschnitt 7). | Streichen oder begründen. | Keine. |
| C11 | Gering | Titelei | Kein menschlicher Autor; Datum und Versionsangabe nur in Fußnote. | Für arXiv und Zeitschrift erforderlich. | Keine. |

Gegenbeispiele kann ich zu keinem Befund angeben, weil keiner eine falsche Aussage betrifft.

### Vorgeschlagene Textkorrekturen (English)

**Replacement for the paragraph “The second rank bound” (C1).**

> Let `W` be the `ℚ`-span of `1` and all entries of `H` and `e`. The second system confines `(H,e)` to a rational affine space of dimension `δ(B)`, so `dim_ℚ W ≤ 1+δ(B)`. Fix `y₀ ∈ Y` with `Φ_{y₀} ≠ 0` and a rational `u` with `det G(u) ≠ 0` and `Φ_{y₀}(u) ≠ 0`.
>
> *Claim: `W ⊆ (t−u)W`.* Suppose not, and pick `v₀ ∈ W ∖ (t−u)W`. Choose a `ℚ`-linear functional `L` on the finite-dimensional space `W + tW` with `L = 0` on `(t−u)W` and `L(v₀) ≠ 0`. Then `L(tv) = uL(v)` for all `v ∈ W`. Every entry of `G H = (G₀+tG₁)H` has the form `w₁ + t w₂` with `w₁, w₂ ∈ W`; hence applying `L` entrywise gives `G(u)L(H) = L(1)I`, and in the same way `G(u)L(e) = L(1)d(u)`. If `L(1) = 0`, invertibility of `G(u)` gives `L(H) = 0` and `L(e) = 0`, so `L` vanishes on `W`, contradicting `L(v₀) ≠ 0`. Scale `L(1) = 1`. Then `L(z_y(t)) = z_y(u)` for every `y ∈ Y`, and applying `L` to `(d₀+y+t d₁)ᵀ z_y(t) = c_y` gives `f_y(u) = c_y`, that is `Φ_y(u) = 0` for all `y ∈ Y`. This contradicts the choice of `u`.
>
> Since multiplication by `t−u` is injective, `(t−u)W` and `W` have the same dimension, so `(t−u)W = W` and `tW ⊆ W`. As `1 ∈ W`, we get `ℚ[t] ⊆ W`. Since `t` is algebraic, `K = ℚ(t) = ℚ[t]`, and `[K:ℚ] ≤ dim W ≤ 1+δ(B)`. Note that `L` is only `ℚ`-linear; it is never applied to a product of two elements of `W`.

**Addition to Theorem 1 (C4).**

> Moreover `K` is totally real. By symmetry all statements hold with `A` and `B` exchanged. No bound in terms of the rank profile exists when both defects are at least two: Dixon's second mechanism gives configurations with `δ(A) = δ(B) = 2` and transcendental `K`.

**Replacement for the first sentences of “Context” (C2).**

> When the evaluation rank on one side is full, the configuration is obtained from the cross-squares by solving linear equations; this is Schönemann's algebraic solution of metric unfolding (1970), clarified by Gold (1973), and it yields `K = ℚ` at once. We include this case for completeness. By Bolker–Roth (1980) and Whiteley (1984), a complete bipartite framework whose two sides span is infinitesimally rigid unless all its vertices lie on a quadric; in that rigid case `K` is a number field for general reasons. Our contribution is the explicit degree bound, its dependence on the second defect, its validity without any rigidity hypothesis, and its sharpness.

**Section 4 (C6).** Rename the radii, for example `R > ϱ > 0`, and state: “`Δ` is an integer because `3 | n(n²−1)`.”

**Theorem 3 (C7).** “Example 3. The case `k = r = 2` of Section 3 can be made explicit as follows.”

---

## D. Neuheitsbewertung

**Stärkster vertretbarer Anspruch:** Für zwei affin aufspannende Mengen in `ℝʳ` mit rationalen Kreuzquadraten und `δ(A) = 1` ist der Körper aller quadrierten Abstände ein Zahlkörper vom Grad höchstens `1+min{r,δ(B)}`, und diese Schranke wird für jedes zulässige `δ(B)` von endlichen Konfigurationen angenommen. Mit den Ergänzungen aus Abschnitt 9: Der Körper ist total reell, jeder total reelle Körper vom Grad `≤ r+1` tritt auf, und für Defekte `(2,2)` gibt es keine Schranke.

**Nächstliegende Vorarbeiten:** Schönemann (1970) und Gold (1973) für den Vollrangfall; Bolker–Roth (1980) und Whiteley (1984) für die Rolle der Quadriken und die Algebraizität im starren Fall; Jackson–Owen für arithmetische Fragen an Realisierungen (generischer Fall).

Die Aussage „genuinely new“ kann ich nach dieser Suche nicht garantieren. Ich halte D und E für wahrscheinlich neu, A für bekannt, H für redundant.

---

## E. Bewertung der formalen Verifikation

Formal verifiziert ist:

1. Der Satz „Defekte (1,1) ⇒ Grad ≤ 2“ **ab** der Normalform, mit Koeffizientenzertifikaten statt Rangvoraussetzungen.
2. Ein abstrakter modultheoretischer Hilfssatz (`specialization`), der den letzten Schritt der zweiten Schranke trägt.
3. Die Zahlenwerte des Sechseck-Beispiels (Kreuzquadrate, interne Irrationalität).

Nicht formal verifiziert sind: die Normalisierung, die Übersetzung von Rängen in Zertifikate, die Schranke `r+1`, die Herleitung der Hypothese von `specialization`, die gesamte Schärfe, die unendliche Familie, das kubische Beispiel, Ränge und Nichtkollinearität der Sechsecke.

Inhaltlich ist damit von Satz 1 kein Teil durchgehend formalisiert, und von der neuen Hauptaussage D nur der einfachste Schluss. Die Arbeit behauptet das auch nicht; §6 und das README grenzen korrekt ab. Die Verifikation ist reproduzierbar und sauber, aber sie stützt die Hauptaussage kaum.

---

## F. Publikationsbewertung

| Kategorie | Punkte | Begründung |
|---|---|---|
| Mathematische Korrektheit | 9 | Alle Aussagen nachgeprüft, kein Fehler. Ein Punkt Abzug, weil mehrere Schritte nur durch Rekonstruktion prüfbar sind. |
| Originalität | 6 | Fragestellung und Schranke D vermutlich neu; Methoden (Büschel, Sekulargleichung, Eisenstein) sind Standard; A ist bekannt. |
| Bedeutung | 5 | Saubere, abgeschlossene Aussage in einer Nische. Mit 9.1–9.3 (Klassifikation der Körper) eher 6–7. |
| Technische Tiefe | 5 | Der Spezialisierungsschritt ist eine hübsche Idee; sonst lineare Algebra und elementare Zahlentheorie. |
| Darstellung | 4 | Präzise, aber so komprimiert, dass der Leser die Beweise selbst vervollständigen muss; Notationskollision; kein Literaturverzeichnis im üblichen Sinn. |
| Vollständigkeit der formalen Verifikation | 3 | Siehe E. |
| Reproduzierbarkeit | 8 | Prüfsummen, festgelegte Versionen, ein Skript, Laufzeit unter einer Minute bei vorhandenem Cache; alles lief beim ersten Versuch. Abzug für die Lücken in `sharp.py`. |
| Publikationsreife | 4 | Ausformulierung, Literatur und Autorenangabe fehlen. |

**Eignung.**

- **certXiv:** geeignet nach kleineren Korrekturen (C1, C2, C6), als teilverifizierte Arbeit mit klarer Abgrenzung.
- **arXiv:** geeignet nach Ausformulierung und Literaturteil; Kategorien `math.MG` (primär), `math.NT`, `math.CO`. Ein menschlicher Autor ist nötig.
- **Zeitschrift:** in der jetzigen Form nicht. Nach Überarbeitung mit 9.1–9.3 realistisch: *Discrete & Computational Geometry* (wegen der Nähe zu Connelly–Gortler), *Journal of Geometry*, *Beiträge zur Algebra und Geometrie*, *Experimental Mathematics* (mit Betonung von Lean und Skripten). Das Sechseck-Beispiel allein würde als Notiz in *Elemente der Mathematik* oder im *American Mathematical Monthly* passen.

---

## G. Überarbeitungsplan

Geordnet nach Nutzen; Aufwand in Klammern.

1. **Literatur lesen und zuschreiben** (mittel). Volltexte von Schönemann, Gold, Bolker–Roth, Whiteley; A als bekannt kennzeichnen; C2.
2. **Totale Reellheit aufnehmen** (gering). Halbe Seite, 9.1; ersetzt nebenbei das Konvexitätsargument für `Φ_y ≢ 0` nicht, ergänzt es aber und gibt die Schranke `r+1` direkt.
3. **Beweis der zweiten Schranke ausschreiben** (gering). Ein-Punkt-Fassung, C1; damit deckt sich der Text mit `specialization`.
4. **Realisierung aller total reellen Körper** (mittel). 9.2 ausschreiben; ersetzt oder ergänzt die Eisenstein-Konstruktion und macht aus der Gradschranke eine Klassifikation.
5. **Dixon-Beispiel** (gering). 9.3, zehn Zeilen; zeigt, dass die Voraussetzung nötig ist.
6. **Gesamte Arbeit ausformulieren** (hoch). Definitionen, Lemmata mit Nummern, vollständige Beweise, Literaturverzeichnis; Ziel 12–15 Seiten.
7. **Skripte ergänzen** (gering). Kreuzquadrate im Zahlkörper, Ausdünnen, tatsächliches `{0,1,2}`-Produkt, Kollinearität; C5.
8. **Lean: Instanz und Zählung für die Sechsecke** (gering).
9. **Lean: Normalisierung und Zertifikate aus Rängen** (hoch).
10. **Lean: `Φ_y`, `kill`, Satz 1** (sehr hoch). Nur wenn die durchgehende Verifikation ein erklärtes Ziel ist.
11. **Kleinigkeiten** (gering). C6–C11.

---

## H. Abschließendes unabhängiges Urteil

1. **Ist der Hauptsatz wahr?** Ja, nach vollständiger eigener Nachrechnung aller Schritte.
2. **Ist sein Beweis vollständig?** Mathematisch ja; im Text fehlen mehrere Zwischenschritte (C1, C8, C9), die der Leser ergänzen muss. Lücken, die eine neue Idee erfordern, gibt es nicht.
3. **Stimmt die allgemeine Schärfebehauptung?** Ja, für jedes `r ≥ 2` und jedes `0 ≤ δ(B) ≤ N−r−1`, einschließlich `k = 1`, `k = r` und `δ(B) = 0`.
4. **Ist das Ergebnis wirklich neu?** Für die defektabhängige Schranke D und ihre Schärfe habe ich keine Quelle gefunden und halte Neuheit für wahrscheinlich. Der Vollrangfall A ist bekannt. Die Suche war begrenzt; sicher ist das nicht.
5. **Welches Ergebnis ist wissenschaftlich am wertvollsten?** Die Schranke `1+min{r,δ(B)}` mit dem Spezialisierungsargument. Mit den Ergänzungen wäre es die Klassifikation: genau die total reellen Körper vom Grad `≤ r+1`.
6. **Stärkster Grund, noch nicht zu publizieren?** Die Arbeit ist in dieser Kürze nicht begutachtbar, und die Literatureinordnung beruht auf einer Suche ohne Volltexte der vier wichtigsten Vorarbeiten.
7. **Was würde ich ändern, bevor ich meinen Namen daruntersetze?** Schönemann und Bolker–Roth im Original lesen und A korrekt zuschreiben; die Beweise ausschreiben; die totale Reellheit, die Umkehrung und das Dixon-Beispiel aufnehmen; Satz 3 zum Beispiel herabstufen; die Skripte an den Text angleichen; die Abdeckung durch Lean als Tabelle in die Arbeit setzen.

---

## Anhang: Dateien dieses Gutachtens

- `checks/indep.py` – unabhängige exakte Kontrollen (Sechsecke, Kubik, Eisenstein-Konstruktion mit Geometrie, Ausdünnen, Produkte).
- `checks/extra.py` – Sturm-Ketten, Realisierung von `x³−3x+1` und `x⁴−4x²+2`, Suche nach rationalen Kreuzabständen.
- `checks/Suggest.lean` – typgeprüfte Zielaussagen (Beweise `sorry`).
- `checks/lean-rebuild.log` – Protokoll des Neubaus mit Axiomberichten und `leanchecker`.

Quellen der Literatursuche: [Schönemann 1970](https://doi.org/10.1007/BF02310794) · [Gold 1973](https://www.doi.org/10.1007/BF02291494) · [Bolker–Roth 1980](https://msp.org/pjm/1980/90-1/p04.xhtml) · [Whiteley 1984](https://msp.org/pjm/1984/110-1/pjm-v110-n1-p22-s.pdf) · [Connelly–Gortler](https://arxiv.org/abs/1502.02278) · [Connelly–Gortler–Theran](https://arxiv.org/abs/2105.01389) · [Maehara–Tokushige 2001](https://n-tokushige.github.io/x/when.pdf) · [Maehara 2022](https://arxiv.org/abs/2212.11231) · [Jackson–Owen](https://arxiv.org/abs/1207.1580) · [Owen–Power 2007](https://www.ams.org/journals/tran/2007-359-05/S0002-9947-06-04049-9)
