# Entsprechung von PDF und Lean

**Nachtrag vom 22. Dezember 2026.** Für die Parameter auf Seite 9 folgt K = 1400 aus dem späteren Satz [Twelve.constant](../MAATSO10/TwelveResult.lean). [BenchmarkReview](../verification/BenchmarkReview.lean) prüft diesen Spezialfall und den gerundeten Cayley-Wert auf Seite 6. Die allgemeine explizite Formel für m bleibt separat zu prüfen.

Grundlage ist die zwölfseitige englische Diskussionsfassung von Christof Krieg, *Same Hessian, Different Ground States. A sharp degree bound with fixed cubic couplings in SO(10)*, Version 1.1 vom 17. Dezember 2026. Die Seitenzahlen beziehen sich auf die PDF. Für die Gleichungen wurde außerdem `main.tex` aus `Krieg_SO10_Supplement_v1.1_2026.zip` herangezogen. Die Originaldateien sind durch [SHA-256](paper.sha256) identifiziert.

## Feldraum und Konventionen

| Paper | Lean | Bedeutung |
|---|---|---|
| \(E=\mathbb R^{10}\) | `Axis := Fin 10`, `Vec` | Papierindizes 1 bis 10, Lean-Indizes 0 bis 9 |
| \(\Lambda^4 E\) | `Four := Blade → ℝ` | `Blade` ist eine vier-elementige Teilmenge. `e` wertet ein geordnetes Tupel mit seinem Vorzeichen aus. |
| \(X_{ijkl}\) | `e X i j k l` | `flip₁`, `flip₂`, `flip₃`, `pair_swap`, `e_pack` und `pack_e` sichern Alternierung und Rückübersetzung. |
| \(Q\) auf 45 Paaren | `Q X`, `op X` auf 100 geordneten Paaren | Doppelte Indizes verschwinden. Bei einem internen antisymmetrischen Paar gibt es zwei Orientierungen. |
| \(N=\|X\|^2\) | `N X` | Summe der geordneten Komponentenquadrate geteilt durch 24. `N_coords` beweist die Übereinstimmung mit der Summe über 210 unabhängige Koordinaten. |
| \(C,\operatorname{tr}Q^4\) | `C X`, `tr4 X` | Die geordneten Spuren dritter und vierter Ordnung werden durch \(2^3\) bzw. \(2^4\) geteilt. `trace₂`, `trace₃` und `trace₄` prüfen die Spuren der geordneten Matrix. |
| \(T_{ij}\), \(D\), \(P\) | `T X i j`, `D X`, `P X` | Bei \(T\) wird durch \(3!\) geteilt. Für symmetrische Matrizen wird die Spur des Quadrats als Summe der Eintragsquadrate ausgewertet. |
| \(X_0,\Phi,X_C\) | `X₀ v`, `phi`, `XC v b` | Bitmasken geben die Träger der unabhängigen Einträge an. Die Vorzeichenwahl für \(X_C\) gilt im Parameterintervall, in dem \(b\ne0\) ist. |
| \(\mathcal O=SO(10)X_0\) | `Orbit v x`, `Moves` | `Special` verlangt Determinante eins. `liftPair` ist die Wirkung auf Paarindizes. `changeAxes` gibt den Rückzug mit der transponierten Matrix. |
| \(V_0,\widehat V_6\) | `V v a b l`, `Vhat v a b l K` | `l` bezeichnet \(\lambda\). Der Faktor des Zusatzterms ist exakt \(K/v^2\). |
| \(\|U\|^2\), \(U=\nabla C/6\) | `gradientSq`, `Z4` | `Z4_gradient` beweist, dass die alternative Quartik aus der gekreuzten Kontraktion genau dieses Normquadrat ist. |
| \(\|X\wedge X\|^2\) | `wedgeSq X` | Summe über geordnete Achteltupel, geteilt durch \(8!\). `wedge` ist die explizite Shuffle-Formel. |
| \(V''(X_0)\), Ableitungen bis Ordnung 3 | `Hess`, `SameJet 3` | Gleichheit der kontinuierlichen multilinearen Abbildungen in den festen Feldkoordinaten, einschließlich des Werts bei Ordnung null. |
| Polynomgrad | `DegreeLE n F` | Existenz eines `MvPolynomial Blade ℝ` mit Gesamtgrad höchstens \(n\), das überall \(F\) auswertet. |
| Kleinster Grad | `IsLeast (degrees …) 6` | Die kleinste mögliche Gradobergrenze ist genau der kleinste erreichbare Grad. |
| \(\operatorname{argmin}\widehat V_6=\mathcal O\) | `ExactGround` | Für jedes Feld wird globale Minimalität in beiden Richtungen mit der Bahnzugehörigkeit verglichen. |

Der natürliche Normraum für Mathlibs Differentialrechnung auf `Four` ist der endlichdimensionale Produktraum. Das euklidische Skalarprodukt des Papers ist explizit durch `coord_dot` und `N_coords` realisiert. Die Ableitungen werden als multilineare Abbildungen verglichen. Die Norm eines Gradienten wird aus den orthonormalen Einzelkoordinaten gebildet. Es erfolgt keine Ersetzung des vorgeschriebenen Hessetensors durch seine Eigenwerte.

## Seiten und Beweise

| PDF | Inhalt und Beweisstatus | Wichtigste Dateien |
|---|---|---|
| S. 1 | Zusammenfassung und Abbildung der Energiepfade. Die Grafik wird nicht als Beweis verwendet. | Die Aussagen werden auf den folgenden Seiten einzeln zugeordnet. |
| S. 2, Gl. (1) | Definitionen und Normierung | [Four](../MAATSO10/Four.lean), [Measure](../MAATSO10/Measure.lean), [Realization](../MAATSO10/Realization.lean), [Traces](../MAATSO10/Traces.lean) |
| S. 2, Theorem 1 | Bewiesen unter den ursprünglichen Parameterbedingungen. `paper_v11` schreibt beide Klassen und den Stabilisator aus. | [Paper](../MAATSO10/Paper.lean), [Main](../MAATSO10/Main.lean), [TheoremOne](../MAATSO10/TheoremOne.lean) |
| S. 2, Gl. (2) | Cayley-Wert und strikte Energieabsenkung. Die endlichen Spuren werden direkt berechnet. Die Aufteilung in sieben Eigenwertblöcke wird dazu nicht benötigt. | [Coordinates](../MAATSO10/Coordinates.lean), [Exact](../MAATSO10/Exact.lean), [Cayley](../MAATSO10/Cayley.lean), [Witness](../MAATSO10/Witness.lean) |
| S. 3, Gl. (3) | \(D\ge0\), geordnete Eigenbasis, Charakterisierung der Nullstellen bei positiver fester Norm und Orientierungskorrektur | [Defect](../MAATSO10/Defect.lean), [Spectral](../MAATSO10/Spectral.lean), [SupportFour](../MAATSO10/SupportFour.lean), [Simple](../MAATSO10/Simple.lean), [Nearest](../MAATSO10/Nearest.lean) |
| S. 3, Tabelle | Die vier Prüfrichtungen und die Positivität der angegebenen Zahlen sind bestätigt. Die Krümmungsschranke für beliebige Normalrichtungen folgt direkt aus der Spurrechnung und der Drehung einzelner Achsen. Die vollständige Darstellungstheorie der Sektoren ist nicht erforderlich. | [Probes](../MAATSO10/Probes.lean), [Rows](../MAATSO10/Rows.lean), [Witness](../MAATSO10/Witness.lean) |
| S. 4, Schritt 1 | Grad- und Invarianzerhaltung bei Spiegelungsmittelung. Für den Widerspruch genügt Gleichheit an den spiegelungsfesten Geraden und am Cayley-Zeugen. | [Reflection](../MAATSO10/Reflection.lean), [Lower](../MAATSO10/Lower.lean), [Upper](../MAATSO10/Upper.lean) |
| S. 4, Gl. (4) | Hesse-Matrix aus echten Ableitungen und Determinante, Unabhängigkeit und Graphmuster. [Direkter Beweis der Zählung](Invariantenzahl.md) durch symmetrische Tensoren und ebene Drehungen. | [MatrixProof](../MAATSO10/MatrixProof.lean), [Projection](../MAATSO10/Projection.lean), [Rank](../MAATSO10/Rank.lean), [Count](../MAATSO10/Count.lean), [Grading](../MAATSO10/Grading.lean) |
| S. 4, Schritt 3 | Ausschluss des führenden Grades fünf, radialer und transversaler Test, Widerspruch durch `rank_upper` | [Odd](../MAATSO10/Odd.lean), [Lines](../MAATSO10/Lines.lean), [Lower](../MAATSO10/Lower.lean), [Upper](../MAATSO10/Upper.lean) |
| S. 5, erste Absätze | Vollständiger Vergleich der Ableitungen auf der Bahn | [Jets](../MAATSO10/Jets.lean), [Action](../MAATSO10/Action.lean), [Orbit](../MAATSO10/Orbit.lean) |
| S. 5, Identität | Direkter Tensorbeweis mit \(2(1+16+18)=70\) Shuffle-Beiträgen, benachbarten Vertauschungen und drei Kontraktionen. Die Invariantenzählung wird umgangen. | [Shuffle](../MAATSO10/Shuffle.lean), [Alternating](../MAATSO10/Alternating.lean), [Contractions8](../MAATSO10/Contractions8.lean), [Exterior](../MAATSO10/Exterior.lean) |
| S. 5, Ungleichung | Die [direkte Normabschätzung](Normabschaetzung.md) beweist die Ungleichung mit derselben Konstante über Einfügen und Entfernen von Achsen. | [CAR](../MAATSO10/CAR.lean), [PairBound](../MAATSO10/PairBound.lean), [Portion](../MAATSO10/Portion.lean), [Total](../MAATSO10/Total.lean) |
| S. 5, Abschluss | Globaler Stabilitätssatz über den positiven Abstand des Basisterms von null auf dem negativen Bereich und quadratische Ergänzung | [Taylor](../MAATSO10/Taylor.lean), [Local](../MAATSO10/Local.lean), [Compact](../MAATSO10/Compact.lean), [Stability](../MAATSO10/Stability.lean), [Main](../MAATSO10/Main.lean) |
| S. 6–7 | Die allgemeine explizite Schwelle und der andere Stabilisator \(V_6\) sind nicht Teil des verifizierten Ergebnisses. | `TheoremOne` verlangt die Existenz einer Schwelle, keinen Zahlenwert. |
| S. 8 | Die ganze Ebene \(re_{1234}+ze_{5678}\) und die vierte Ableitung \(216K\) in Richtung \(w\) sind bewiesen. Streuamplituden und Feldumdefinitionen sind nicht formalisiert. | [Fourth](../MAATSO10/Fourth.lean) |
| S. 9–11 | Weitere Vergleichspotentiale, Schleifen, physikalische Deutung und der separat dokumentierte negative Kopplungstest liegen außerhalb von Theorem 1. | Keine Folgerung zu Quanteneffekten oder zur Vereinheitlichung. |
| S. 12 | Numerische und ganzzahlige Gegenkontrollen. Die Weyl-Charakterrechnung bleibt eine externe Kontrolle. | [Ausgabe des Skripts](../logs/audit_math.txt), [Axiomenabfragen](../logs/axioms.txt) |

## Kontrolle der Aussage von Seite 2

- `Conditions` kodiert \(v,a,\lambda>0\) und \(\sqrt{14}/4<|b|/a<8/3\), mit beiden Grenzen strikt. `admissible_example` prüft \(v=a=b=\lambda=1\) als zulässigen Fall.
- `GlobalAt` verlangt den Vergleich mit **allen** Feldern. `HessianCandidate` fordert diesen Vergleich am Referenzfeld sowie den vollständigen Hessetensor. `JetCandidate` fordert die volle Bedingung für jedes \(x\) aus der Bahn und jede Ordnung \(0\le j\le 3\). Beide Klassen verwenden `Invariant` für SO(10).
- `degrees` erfasst erreichbare Gradobergrenzen. `IsLeast` beweist Erreichbarkeit und Optimalität. `DegreeLE 6` zusammen mit `¬ DegreeLE 5` weist dem konstruierten Stabilisator den exakten Grad sechs zu.
- `ExactGround` ist eine Äquivalenz, keine bloße Inklusion. Die Quantorenfolge ist \(\exists K_0\ge0\;\forall K>K_0\). Das vollständig ausgeschriebene [`paper_v11`](../MAATSO10/Paper.lean) folgt durch Entfaltung der Definitionen aus `theorem_one`. Die [Lean-Ausgabe](../logs/statements.txt) enthält beide Fassungen.

## Rechenskripte und abweichende Beweiswege

`checks/fields.py` bestimmt die Konventionen der Basis. `checks/cayley.py` und `verification/audit_math.py` liefern die Vergleichswerte. `checks/cubic_match.py` dokumentiert den numerischen Vergleich dritter und vierter Ableitungen. Für die Gleichheit der dritten Ableitungen verwendet Lean die Produktregel und das Verschwinden von \(C\) und \(C'\) auf der Bahn.

Die [separate Koordinatenkontrolle](../tools/cayley_coordinates.py) entwickelt die sechs Paare aus dem Quadrat der Kählerform und die acht reellen Beiträge der komplexen Volumenform. [Alle Vorzeichen und Masken](../logs/cayley_coordinates.txt) stimmen mit der expliziten Eingabe in Lean überein. Dieser Abgleich ist eine zusätzliche Skriptkontrolle. Lean startet mit den expliziten reellen Komponenten.

Die 14 Terme von \(\Phi\) liefern die geordneten ganzzahligen Summen \(336,1344,9408\). Division durch \(24,8,16\) ergibt \(14,168,588\). Die vier Prüfrichtungen sind \(e_{5678}\), \(e_{1567}\) und \(e_{1256}\pm e_{3456}\). Die beiden letzten haben Normquadrat zwei. Lean teilt durch dieses Normquadrat. Für eine homogene Quartik \(F\) ist die zweite Ableitung bei \(v e\) entlang \(y\) genau

\[
v^2\bigl(F(e+y)+F(e-y)-2F(e)-2F(y)\bigr).
\]

Die entsprechende kubische Formel trägt den Faktor \(v\) und enthält keinen letzten Term \( -2F(y)\). [Interpolation](../MAATSO10/Interpolation.lean) beweist beide Beiträge zusammen. So reichen der Referenzwert und drei Felder je Richtung. Die Tabellen `TableRef` und `TableA` bis `TableD` werden einschließlich aller relevanten Matrixeinträge im Kernel kontrolliert.

Die formale Definition des äußeren Quadrats arbeitet mit expliziten Permutationen. Sie ist nicht über \(2D-P\) definiert. Ein zusätzlicher Vergleich mit einer abstrakten `ExteriorAlgebra`-Darstellung von Mathlib ist nicht enthalten. Die Übereinstimmung der hier gewählten Koordinatenkonvention mit der PDF bleibt wie bei jeder Übersetzung eine Frage der mathematischen Lesekontrolle.

Im Skript `checks/fields.py` ist `corrected` der Stabilisator von Theorem 1 mit \(v=1\). Die Funktion `six` bezeichnet das andere Vergleichspotential auf Seite 7. Lean behandelt in `Vhat` beliebiges positives \(v\) und stellt den Faktor \(v^{-2}\) explizit wieder her.

Für den globalen Schritt wird statt des Quotientenmaximums in Gleichung (5) die Funktion \(B=\lambda(N-v^2)^2+aP\) verwendet. Auf dem Abschluss von \(\{V_0<0\}\) liegen keine Bahnpunkte. Dessen Schnitt mit \(\{B\le1\}\) ist kompakt, und \(B\) ist dort strikt positiv. Für einen leeren Schnitt genügt \(\delta=1\), sonst liefert das Minimum eine Schranke \(B\ge\delta>0\) auf dem gesamten negativen Bereich. Dort gilt

\[
 4Kv^2\widehat V_6 = v^2(4KB-b^2v^4)+(2KC+bv^3)^2.
\]

Somit reicht \(K>b^2v^4/(4\delta)\). Die Wahl von \(\delta\) ist ein Existenzbeweis. Die Aussage über alle hinreichend großen \(K\) bleibt vollständig erhalten. Die Zahl 1400 aus dem späteren Anwendungsbeispiel wird daraus nicht abgeleitet.
