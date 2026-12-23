# Reichweite und offene Nebenfragen

**Nachtrag vom 22. Dezember 2026.** Für die Parameter auf Seite 9 folgt K = 1400 aus dem späteren Satz [Twelve.constant](../MAATSO10/TwelveResult.lean). [BenchmarkReview](../verification/BenchmarkReview.lean) prüft diesen Spezialfall und den gerundeten Cayley-Wert auf Seite 6. Die allgemeine explizite Formel für m bleibt separat zu prüfen.

**Für Theorem 1 besteht keine offene Beweisverpflichtung.** Die bedingten Zwischensätze können in den Protokollen neben dem Endergebnis auftauchen. Maßgeblich sind [`MAAT.theorem_one`](../MAATSO10/Main.lean) und [`MAAT.paper_v11`](../MAATSO10/Paper.lean).

## Was aus den früheren Lücken geworden ist

| Frühere Beweisaufgabe | Erledigung |
|---|---|
| Positive Krümmung und lokale Nichtnegativität | `uniform_normal` und `local_orbit` in [Positive.lean](../MAATSO10/Positive.lean) |
| Obere Schranke von sieben Invarianten | `rank_upper` in [Upper.lean](../MAATSO10/Upper.lean), ergänzt durch die gradweise Zerlegung [Grading.lean](../MAATSO10/Grading.lean) |
| $\lVert X\wedge X\rVert^2\le D(X)$ | `wedge_le_defect` in [Total.lean](../MAATSO10/Total.lean) |

Die drei Schritte sind unabhängig von der Wahl eines numerischen Testfelds. Die Bahncharakterisierung `orbit_iff` und die zweiseitige Beweiskette über `theorem_one_of_wedge` benötigen keine zusätzlichen Postulate.

## Welcher Hilfsweg bleibt teilweise formalisiert?

[Estimate.lean](../MAATSO10/Estimate.lean) formuliert unter `HodgeTransfer` die Existenz bestimmter Koordinaten auf einer Neunerebene. [Normal.lean](../MAATSO10/Normal.lean) beweist die dortige Abschätzung für disjunkte Paare. Die orthogonale Normalform samt Übertragung in genau dieses Koordinatenmodell ist als separater Hilfssatz unbewiesen. `estimate`, `stabilization_of_geometry` und `theorem_one_reduction` sind Folgerungen **unter** dieser Annahme.

Der Endbeweis verwendet stattdessen die [direkte Operatorrechnung](Normabschaetzung.md). Der [ausgegebene Beweisterm](../logs/statements.txt) lautet `theorem_one_of_wedge h wedge_le_defect`. Damit ist die Ungleichung für beliebige Vierformen in zehn Dimensionen bewiesen. Eine Alternative zum im Text gewählten Beweisweg ändert die Aussage des Theorems nicht.

## Was außerhalb des Abschlusses liegt

- Die unabhängige Weyl-Charakterrechnung für die komplexifizierte SO(10)-Darstellung ist eine reproduzierte Skriptkontrolle. Lean zählt die reellen O(10)-Invarianten der Spiegelungsreduktion und beweist die Gradgrenze für die ursprüngliche **SO(10)**-Klasse.
- Die vollständige Zerlegung in irreduzible Sektoren, alle Einträge der Massentabellen und die allgemeine explizite Schranke auf Seite 6 sind nicht als Lean-Sätze überprüft.
- Beiträge zu Streuamplituden, Schleifenkorrekturen und der physikalischen Interpretation sind kein Teil von Theorem 1. Die negative Vorhersage des separaten Kopplungstests bleibt unverändert.
- Die Prüfung des Lean-Kernels bezieht sich auf formale Definitionen. Eine fachliche Kontrolle, ob diese die beabsichtigte Bedeutung des Texts treffen, ist eine andere Aufgabe. Dazu dienen die [Zuordnung zum Paper](PDF-Lean.md) und die ausgeschriebene Fassung des Satzes.
