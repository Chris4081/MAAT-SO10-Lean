# Fortschrittsbericht zur formalen Verifikation

**Nachtrag vom 22. Dezember 2026.** Für die Parameter auf Seite 9 folgt K = 1400 aus dem späteren Satz [Twelve.constant](../MAATSO10/TwelveResult.lean). [BenchmarkReview](../verification/BenchmarkReview.lean) prüft diesen Spezialfall und den gerundeten Cayley-Wert auf Seite 6. Die allgemeine explizite Formel für m bleibt separat zu prüfen.

**Same Hessian, Different Ground States · Paper v1.1 · Lean-Projekt 1.0.1 · 17.12.2026**

Die folgenden zehn Schritte betreffen das erste Paper. Die [Erweiterung vom 19.12.2026](Symmetrie.md) hat einen eigenen Bericht. Der [Nachtrag zum festen Zweifeldmodell](Kappa4.md) schließt die globale Prüfung bei κ = 4. Die verlinkten gemeinsamen Prüfprotokolle umfassen auch diese Erweiterungen.

Der [Bericht zur zwölften Bedingung](Twelve.md) dokumentiert die Grenzen κ ≥ 1,1575 und K ≥ 0,0351 und die offene Frage für konstantes K = 0,03.

## Ergebnis

**Theorem 1 ist in der dokumentierten Koordinatendarstellung vollständig in Lean 4 bewiesen.** Die einzige Voraussetzung des [Hauptsatzes](../MAATSO10/Main.lean) ist `Conditions v a b l`. Sie umfasst genau die fünf Ungleichungen von Seite 2. Die [ausgeschriebene Fassung](../MAATSO10/Paper.lean) nennt diese Ungleichungen einzeln. Das Beispiel \(v=a=b=\lambda=1\) erfüllt sie.

```lean
theorem theorem_one {v a b l : ℝ} (h : Conditions v a b l) : TheoremOne v a b l :=
  theorem_one_of_wedge h wedge_le_defect
```

An der einfachen Bahn stimmen Wert und Ableitungen bis Ordnung drei überein. Das Ausgangspotential besitzt dennoch am Cayley-Feld einen strikt tieferen Wert. Nach Addition von \(KC^2/v^2\) ist für jedes hinreichend große \(K\) die einfache Bahn genau die Menge aller globalen Minima. Beide im Paper beschriebenen Klassen haben den kleinsten erreichbaren Polynomgrad sechs.

## Die zehn Arbeitsschritte

| Nr. | Arbeitsziel | Stand | Nachweis |
|---|---|---|---|
| 1 | Lean und Mathlib | Eingerichtet und geprüft | Lean 4.24.0, Mathlib v4.24.0 und Lake-Manifest. `sh tools/check.sh` baut und prüft das Projekt. |
| 2 | Vierformraum | Bewiesen | `rank_four`, `e_pack`, `pack_e`, `coord_dot` und `N_coords` verbinden 210 Koordinaten mit alternierenden Tensoren und dem euklidischen Skalarprodukt. `change_op` realisiert die Wirkung auf Paarindizes. |
| 3 | Determinante | Bewiesen | `measured_eq` identifiziert die Matrix aus tatsächlichen Richtungsableitungen mit der ganzzahligen Matrix. `measured_det` ergibt exakt −2304. |
| 4 | Cayley-Gegenbeispiel | Bewiesen | `phi_data` ergibt \(N=14,\ C=168,\ \operatorname{tr}Q^4=P=588\). `cayley_value` und `cayley_counterexample` beweisen den strikten Energievergleich im Parameterintervall. |
| 5 | Äußeres Quadrat | Bewiesen | `exterior_identity` liefert \(P=2D-\|X\wedge X\|^2\) für jedes \(X\). Die Rechnung umfasst alle 70 Beiträge und die Norm als Summe der Komponentenquadrate. |
| 6 | \(P\ge D\ge0\) | Bewiesen | `wedge_le_defect`, `D_nonneg` und `quartic_bounds` gelten für jedes Feld. `orbit_iff` charakterisiert \(D=0\) bei fester positiver Norm. |
| 7 | Ableitungen bis Ordnung drei | Bewiesen | `orbit_jet` vergleicht den Wert und die vollständigen Fréchet-Ableitungen für jedes \(K\) auf der ganzen Bahn. |
| 8 | Globale Stabilisierung | Bewiesen | `stabilization` liefert die Existenz einer Schwelle und genau die geforderte Minimierermenge für alle größeren \(K\). |
| 9 | Invarianten und Minimalität | Bewiesen | `rank_lower` und `rank_upper` schließen die O(10)-Zählung. `graded_basis` und `graded_count` liefern die Aufteilung 1, 0, 1, 1, 4. `minimal_hessian_bound` und `minimal_jet_bound` schließen alle Grade bis fünf für SO(10) aus. `sextic_exact` zeigt den exakten Grad des Beispiels. |
| 10 | Theorem 1 | Bewiesen | `theorem_one` und `paper_v11` enthalten beide Aussagen zur Minimalität und die gesamte Existenz- und Stabilisierungsaussage. |

Zusätzlich beweisen `blind_plane` und `fourth_signal` die Übereinstimmung auf der im Paper untersuchten Ebene und die Differenz \(216K\) der vierten Richtungsableitung in der normierten Richtung \(w\).

## Was teilweise formalisiert oder offen ist

**Innerhalb des formulierten Hauptsatzes ist keine Beweislücke offen.** Von den Beweiswegen des Papers ist der ursprüngliche Hilfsweg über die Normalform auf der Neunerebene teilweise formalisiert. Die dazugehörige Aussage `HodgeTransfer` bleibt separat offen. Die [Operatorrechnung](Normabschaetzung.md) beweist dieselbe benötigte Schranke ohne diese Annahme. Der [Überblick über Nebenfragen](Offene-Lemmata.md) grenzt weitere Aussagen ab, insbesondere das konkrete Beispiel \(K=1400\) und die späteren physikalischen Abschnitte.

Die [Zuordnung zum PDF](PDF-Lean.md) dokumentiert alternative Beweiswege, Normierungen, die [Invariantenzählung](Invariantenzahl.md) und die [lokale Stabilitätsrechnung](Normalrichtungen.md). Es wurde keine Hypothese des Hauptsatzes verschärft und keine seiner Schlussfolgerungen ausgelassen.

## Ergebnis der Kontrollen

- Die [ersten 104 von 806 Axiomenabfragen](../logs/axioms.txt) melden jeweils ausschließlich `propext`, `Classical.choice` und `Quot.sound`. Die beiden Hauptfassungen stehen an Position 103 und 104. Die [Definitionen und Satztypen](../logs/statements.txt) erlauben die gesonderte Prüfung, welche Voraussetzungen der jeweilige Satz hat.
- Der Quelltext enthält weder zusätzliche Projektaxiome noch `sorry` oder `admit`. Die numerischen Zertifikate verwenden keine externe Entscheidungsprozedur als Beweisgrundlage. `decide +kernel` rechnet im Lean-Kernel.
- Die [Hauptkopie](../logs/build.txt) und der [Zweitbuild](../logs/rebuild.txt) wurden mit derselben Lean-Werkzeugkette und denselben Mathlib-Paketen geprüft. Die zweite Kopie startete ohne Projektkompilate. Für Version 1.0.1 wurden alle 81 Projektmodule in der zweiten Kopie neu gebaut. Die 104 Axiomenlisten und die ausgegebenen Satztypen stimmen in beiden Läufen mit denen der Vorgängerversion überein.
- Alle [23 erzeugten Lean-Dateien einschließlich der Erweiterung](../logs/generated.txt) sind bytegenau reproduzierbar. Die 13 Feldwerte für die Hesse-Matrix und die Interpolation werden in Lean kontrolliert. Für den Cayley-Zeugen wurden die ganzzahligen Summen zusätzlich ohne dünn besetzte Tabellen geprüft.
- Der Kontrolllauf von `verification/audit_math.py` aus dem Supplement lieferte dieselbe [Textausgabe](../logs/audit_math.txt) wie das Archiv. Die Weyl-Multiplizitäten und die 35 Testformen sind separate Rechenkontrollen.
- Die [23 Prüfsummen im Supplement](../logs/supplement.txt) und die [Prüfsummen beider PDFs und des Archivs](../logs/originals.txt) stimmen. Das Original blieb unverändert.

## Formulierung für eine Forschungsnotiz

> Theorem 1 von „Same Hessian, Different Ground States“ v1.1 wurde in einer expliziten Koordinatendarstellung von \(\Lambda^4\mathbb R^{10}\) in Lean 4 mit Mathlib formalisiert und maschinell geprüft. Der Beweis umfasst die Graduntergrenze, die Übereinstimmung aller Ableitungen bis einschließlich Ordnung drei auf der Bahn und die globale Stabilisierung für hinreichend große \(K\). Die mathematische Übersetzung ist separat dokumentiert. Die physikalischen Folgerungen späterer Abschnitte sind von der Verifikation des Hauptsatzes ausgenommen.

Die spätere Zweifeld-Erweiterung wird getrennt dokumentiert. Siehe [Schwellensatz, verifizierte Teilresultate und offene Cayley-Vermutung](KappaStar.md).

[Zur PDF-Zuordnung](PDF-Lean.md) · [Zum Projekt](../README.md)
