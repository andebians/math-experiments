# Entscheidungsprotokoll Experiment 009 (bis 2026-12-10 privat)

- 00:12 CET (2026-12-10) Start (Zeitstempel der ersten Shell-Ausgabe; die Nachricht des Nutzers kam unmittelbar davor).
- ~00:30 CET Entscheidung nach Literatur und Kontrollfällen: Einzelfrage =
  nicht-induzierte Variante (Nichtkanten ohne Bedingung):
  (a) S-unabhängiges Endlichkeitskriterium "endlich für jedes S <=> keine Turm-Einbettung"
      (Folgerung aus Theorem C bei GHT II, wie deren Thm 5.1 für die induzierte Variante);
  (b) erstes echtes Effektivitätshindernis: K_{2,3} <=> allgemeine 4-Term-S-Einheitengleichung;
      Prüfung von Alpöges FourTermEquation genau dort; F?o~_ (7 Knoten) als 5-Term-Fall.
  Nicht verfolgt: induzierte Variante (GHT I/II), Komplexität der Turm-Einbettung.
- 2026-12-10 ~01:03 CET Fortsetzung auf Wunsch des Nutzers: die fünf unerklärten
  8-Knoten-Graphen. Externes Feedback (anderes Modell) nannte Neuheit als Priorität 1 -> Neuheitsprüfung
  parallel durch einen Hintergrund-Agenten (Arithmetik: Evertse–Győry 2015, Győry 1980–2008, Zitate von GHT;
  Graphentheorie: Teilgraphen von Turmgraphen, achsenparallele Richtungsnetze; KI-Repos).
  Mathematischer Plan: "Stufe" = größte Termzahl der S-Einheitengleichungen (feste Koeffizienten), die eine
  S-unabhängige Herleitung braucht; Beweiser als UND-ODER-Suche über abstrakte Verschwindensmuster.
- ~01:08 Ergebnis: Stufen 4,4,4,4,3 (G?qreW, GCR`sw, GCpdjo, GCZJdg, GCXmdo) -> keine neuen 6-Term-Bausteine.
- ~01:12 Volllauf n=8 fertig (236 s): höchste Stufe 5 (5 Graphen, je F₇ + Knoten vom Grad 2). n=9 mit Vorfilter gestartet.
- ~01:19 Korrektur an mir selbst: Die gierige Stufe einzelner Realisierungen (realisation_levels.py) ist KEINE untere
  Schranke (Verschmelzen kann kleine Gruppen verdecken). Ersetzt durch eine echte Gegenprobe: Strategie des Beweisers
  aufzeichnen und an Realisierungen nachspielen (replay_check.py). S={2}: 2717 Realisierungen [korrigiert am 2026-12-10; zuerst falsch als 3177 notiert] von 12 Graphen ohne
  Befund. S={2,3} (Exponenten ≤ 2) läuft; K₂,₃ 4916 und F₇ 1209966 Realisierungen ohne Befund.
- ~01:22 n=9 fertig (411 s): höchste Stufe 5, 62 Graphen; 12 davon ohne F₇ -> Kodierungsprobe für S={2,3}:
  F₇, H?B@`zI und H?AFCp{ realisieren je 451/452 Klassen, Ausnahme jeweils (1,1,1,1,−4).
- ~01:25 Neuheitsbericht des Agenten: "starr" = S-prim (KLP 2002), coNP-vollständig (Hellmuth 2013), Satz 2 folgt aus
  Evertse–Győry 1988 Thm 2′. Tragende Stellen selbst im Text geprüft (KLP: Definitionen, A_n, basisch ≤ 6;
  Hellmuth Thm 2.12/2.15; EG 1988 Thm 2′; GHT II Beweis Thm 4.1(ii) mit der gemeldeten Lücke). Übersetzung
  EG 1988 -> Graphen selbst nachgerechnet. Entscheidung: Abschnitt 0 umschreiben, Satz 1/2 als "im Kern bekannt"
  führen; Wert der Notiz = Effektivität (Satz 4/5, Stufen) und die Verbindung zu S-primen Graphen.
- ~01:28 H?AFCp{ = A₅ aus KLP; A₃..A₇ haben Stufe 4,5,5,5,5 -> Vermutung "A_n ~ (n+1) Terme" falsch.
  Basische S-prime Graphen bis 9 Knoten berechnet: K₃, K₂,₃, F₇ und drei auf 9 Knoten.
- ~01:32 NOTE.md: Abschnitte 0, 2, 8, 9, 10, 11 angepasst; 12 korrigiert und um 12.6 ergänzt; 13 neu. Nichts veröffentlicht.
- ~01:34 Gegenprobe S={2,3} mit Exponenten ≤ 2 nach K₂,₃ und F₇ abgebrochen (zu langsam für die 8-Knoten-Graphen);
  mit Exponenten ≤ 1 neu: G?qreW 255936, GCR`sw 210920, GCpdjo 106905 Realisierungen ohne Befund; danach Zeitgrenze.
  Rest nur mit S={2} geprüft. In NOTE.md §12.2 eingetragen.
- ~01:50 Abschluss der Fortsetzung. Nichts veröffentlicht, nichts committet.
- 2026-12-10 ~08:26 CET Fortsetzung auf Wunsch des Nutzers: basische S-prime Graphen mit 10/11 Knoten
  auf Stufe 6 durchsucht (code/basic_search.py: geng -Ct, Turm-Test, Kanten-Minimalität, Zertifikate durch Verkleben).
- ~08:30 n=10: 3 basische Graphen (Stufen 4, 5, 4), keine Stufe 6. n=11: 19393 starre, 37 basische; Beweiser-Stufe 6 bei
  5 Graphen (3 basisch: J???FAW`b{?, J??E@_KBv`?, J?AA@r_u?N?). Fehler im Zertifikat korrigiert (nur Bausteine mit
  Stufe <= 5 zählen für "Z5"), n=10 danach unverändert. n=12 (geng -Ct, 12 Teile, nice) läuft seit ~08:27 im Hintergrund.
- ~08:36 Gegenprobe der Stufe-6-Strategien an S={2}-Realisierungen (Exponenten <= 4): alle 5 Graphen ohne Befund.
- ~09:15 Untere Schranken: neues Werkzeug code/exact_level.py (alle Herleitungen nach 12.1, gleiche Hülle wie der
  Beweiser); validiert an K23 (alle 30 S={2}-Realisierungen Stufe 4) und F7 (Maximum 5). Explizite {2,3}-Realisierungen
  von J???FAW`b{? und J??E@_KBv`? haben exakte Stufe 6 -> beide Graphen haben Stufe genau 6. Für J?AA@r_u?N? noch kein
  Zeuge (die kleinsten Kandidaten schließen mit 5).
- ~09:22 Neue Nutzeranweisung: eine Stunde Priorität auf A_n (Beweis "≤ 5 Terme für alle n"). Stufe-6-Arbeit pausiert,
  Ergebnisse oben gesichert; n=12-Lauf läuft weiter.
- ~09:25 A_n (Nutzerauftrag): Statt die Rahmen-Herleitungen des Beweisers (A4–A7: Lauf von links nach rechts über die
  Fünferkreise, Abschluss nicht allgemein übertragbar) per Induktion zu verallgemeinern, Lemma 4 auf eine Kreisbasis
  verschärft (Lemma 4′, Beweis durch Linearität + Turm-Einbettung). A_n hat Basis aus 2 Vierer- und n−3 Fünferkreisen
  -> Satz A: R_S(A_n) effektiv aus 3-/4-/5-Term-Schranken, Koeffizienten 1, für alle n; Korollar unbedingt für |S| ≤ 2.
  Checks: c_B(A_n) = 5 bis n = 12; Lemma 4′ an echten Realisierungen (S={2}: A3–A6; S={2,3}: A3, A4) ohne Befund;
  Zählung n ≤ 9: c_B nie kleiner als die Beweiser-Stufe. Methodenbezogene Untergrenze: exakte Stufe-5-Zeugen für A4–A7.
  A5-Kodierung (Ausweichstrecke) nicht bearbeitet, da nicht nötig; als offen notiert. NOTE_An.md neu; NOTE.md §0 (Punkt 5
  korrigiert: "A_n Stufe ≤ 5 für alle n" war nur für n ≤ 7 gerechnet), §10, §11, §12.7 ergänzt. Nichts veröffentlicht.
- ~09:50 A5-Kodierung (Nutzerauftrag): statt Handfallanalyse eine Konstruktionsfamilie F (Lösung auf
  Z(2,3), Z(1,2) alternierend, vier rechte Ergänzungen) und eine exakte Hyperebenen-Rekursion über alle 480 Wahlen
  (code/a5_encoding.py). Gegenproben: unabhängige Nachprogrammierung über alle ganzzahligen |v_i| ≤ 12; Klassen für
  S={2,3} und S={2,3,5}. Befund: F scheitert genau auf (1,1,1,1,−4), aber A₅ trägt diese Klasse mit anderer Ergänzung
  (explizit, S={2}), F₇ ebenso -> Satz B ohne Ausnahme, Korollar B, Abgrenzung zur Termzahl (NOTE_An.md §6a).
  NOTE.md: §0 Punkte 3, 5, 9, Satz 5 (Titel, Nachtrag, Rechnercheck präzisiert), §10, §12.5, §12.6 angepasst. Nichts veröffentlicht.
- ~11:15 n=12-Lauf (dreiecksfrei, zweifach zusammenhängend) fertig: 524386 Graphen (= geng -Ctu 12), 323962 starr,
  Beweiser-Stufe ≤ 6 für alle -> keine Stufe 7 bei 12 Knoten in dieser Klasse. 143 basisch (10×4, 131×5, 2×6:
  K??ED@_uDgL_, K?AA@agUF_?u), 26 nicht basische mit Stufe 6. Nur eingetragen (NOTE.md §0 Punkt 8, §10, §12.7);
  exakte Stufe der zwei neuen Stufe-6-Basisgraphen nicht berechnet (nicht beauftragt). Nichts veröffentlicht.
- ~14:40 Nutzerauftrag: alles als Experiment 009 in andebians/math-experiments/experiments ablegen. Damit ist die
  Veröffentlichungssperre aus dem Auftrag für diese Ablage aufgehoben; certXiv, ein eigenes Repo und Mails sind nicht
  beauftragt. Abgelegt werden NOTE.md, NOTE_An.md, code/, logs/ (ohne die Teillogs n11parts/ und n12parts/, das
  12-Knoten-Log gzip-komprimiert), nicht lit/ (Fremdtexte). Private Pfade in NOTE.md ersetzt, Vermerke "private"
  im Code entfernt. Englische Seite und README fassen zusammen; eine englische Notiz (PDF) gibt es noch nicht.
- ~15:06 Gegenlesung der englischen Zusammenfassung (README, Seite) durch eine getrennte Instanz gegen Notizen und Logs.
  Befunde und Folgen: Neuheitsvorbehalt zu Lemma 4′ und den A_n-Ergebnissen ergänzt (nach der Neuheitssuche entstanden);
  Satz-B-Gegenprobe genauer beschrieben (nur die Konstruktion nachprogrammiert); "fünf Terme" bei A_n von der Stufe
  getrennt; Laufzeit als Wanduhrzeit angegeben; Reproduktionsangabe auf das Festgehaltene beschränkt, n=12-Befehl in
  NOTE.md §11 ergänzt; in NOTE.md korrigiert: 2717 statt 3177 (§12.2), W-Satz ohne Logbeleg, Sätze zu unteren
  Schranken (Schwierigkeit vs. Methode), "Stufe(A_n) ≤ 5 allgemein" (nur vermutet), "Beweiser schließt alle" (meist
  Verklebe-Zertifikate), lokale Pfade (§11, Alpöge-Quelle), Vollständigkeitsargument für basische Graphen in §12.7.
- ~15:20 Erste Fassung als Experiment 009 veröffentlicht (Commit 53ba3be, ~15:08 CET; Pages-Build geprüft, alle 96 Dateien
  live per SHA-256 gleich). Nachtrag vorbereitet: Die in NOTE.md §11 fehlenden Befehle stehen im Befehlsverlauf der
  Sitzung und sind jetzt eingetragen (Suchen mit 9, 10, 11 Knoten, Zusammenführen, abgeleitete Listen, Nachspielen der
  Stufe 6 mit dem sed-Filter, der in §11 fehlte, A_n-, T3-, W- und Lemma-4′-Läufe); diese Läufe werden mit dem
  veröffentlichten Code wiederholt. `grep` war in der Sitzung eine Shell-Funktion auf Basis von ripgrep; daher steht die
  Zeilenreihenfolge der *_summaries.log zufällig. W-Satz in §12.7 präzisiert (erster Lauf mit früherer Codefassung),
  NOTE_An.md §0 an §3 angeglichen (n ≥ 3), Abstract-Satz der Seite zu Stufe 6 korrigiert. Gutachterbericht, Antworten
  und zweite Lesung kommen unter audit/.
- ~15:24 Nachrechnung abgeschlossen: Alle Befehle des Blocks "Fortsetzung 2 und A_n" in NOTE.md §11 außer der Suche mit 12
  Knoten liefen mit dem veröffentlichten Code in einer frischen Kopie wieder; alle Logs gleich (bis auf Laufzeiten und die
  Zeilenreihenfolge der n=11-Zusammenfassungen). Die beiden Läufe mit Zeitgrenze enden wie im Original.
- ~15:37 Nachtrag zum Eintrag ~00:30: Der Auftrag des Nutzers legte die nicht-induzierte Definition schon fest (Nichtkanten
  ohne Bedingung) und fragte nach Endlichkeit und nach effektiver Aufzählung. Die Entscheidung um ~00:30 hielt diese
  Variante nach Literatur und Kontrollfällen als Einzelfrage fest. (Ergänzt auf Hinweis der zweiten Gegenlesung; der
  Auftrag selbst wird nicht veröffentlicht.)
- ~15:37 Zweite Gegenlesung (audit/referee_report_2.md): alle Befunde erledigt oder zurückgezogen. Rest erledigt: Prüfsummen
  neu, zwei Arbeitspfade in audit/ durch erklärte Platzhalter ersetzt, ein Markdown-Link in Backticks, Einleitung des
  Befehlsblocks in NOTE.md §11 ergänzt, Antworten 9 und 10b präzisiert.
- ~15:38 Nachtrag veröffentlicht: Commit f1009ff (~15:37 CET); Pages-Build geprüft, alle 99 Dateien live per SHA-256 gleich.
- ~16:50 Auf Wunsch des Nutzers wörtliche Zitate seiner Chat-Nachrichten aus diesem Protokoll entfernt (vier Stellen,
  neutral umformuliert) und ebenso aus audit/referee_report_1.md.
