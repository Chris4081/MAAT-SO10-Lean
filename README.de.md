# MAAT-SO10-Lean

**Theorem 1 aus Christof Kriegs „Same Hessian, Different Ground States“, Version 1.1, in Lean 4 mit Mathlib.**  
19. Dezember 2026 · Forschungszweig auf Basis von 1.0.1 · Lean 4.24.0 · Mathlib v4.24.0

**Erweiterung mit zwei Vierformen** · [Prüfbericht](docs/Symmetrie.md) · [Neuer Existenzsatz](MAATSO10/HeavyJets.lean) · [Ausschlusssatz](MAATSO10/SymmetryMetric.lean) · [Projektionsidentitäten](MAATSO10/ChannelIdentities.lean)

Dieselben inneren Symmetrien und dieselben ersten drei Ableitungen nach statischer Elimination des schweren Feldes lassen unterschiedliche globale Minimalität zu. Auch das [feste Zahlenbeispiel](docs/Kappa4.md) ist für das statische Potential bewiesen. Bei M = 6 und g = 3 minimiert die Referenz für κ = 1/2 nur lokal, bei κ = 4 global. Die [archivierte Version 1.0.1](https://doi.org/10.5281/zenodo.25340168) und ihre Metadaten beziehen sich auf das erste Paper. Die Erweiterung ist unveröffentlicht.

**Globale Schwelle** · [Herleitung und offenes Problem](docs/KappaStar.md) · [Schwellensatz in Lean](MAATSO10/ThresholdLaw.lean). Bei der Schwelle $\kappa_*$ kommt mindestens ein weiterer Grundzustand hinzu. Lean beweist 0,76453729957994237228 < $\kappa_{\rm C}$ ≤ $\kappa_*$ < 1,376 und $\kappa_{\rm C}$ < 0,76453729957994237229. $\kappa_{\rm C}$ ist der genaue Wert auf der Cayley-Geraden. Ob er für alle 210 Koordinaten genügt, ist offen.

**Projektion und Spektrum** · [Beweise und Gegenproben](docs/Seven.md) · [Lean-Ergebnisse](MAATSO10/EightResult.lean). Die siebte Bedingung schließt das erste Zahlentupel aus, zusätzliche Spektralschranken das zweite. Bei den festgelegten Parametern ist für κ ≥ 1,376 die einfache Einheitsbahn mit Y = 0 genau die Grundzustandsmenge des Zweifeldmodells. Im Einfeldmodell genügt konstantes K ≥ 0,04147. Für K = 0,03 bleibt [eine Lücke](MAATSO10/ProjectionFloor.lean).

**Früherer Cloud-Abgleich** · [Prüfbericht](docs/Transfer.md) · [Vollständiger Transfer bei 12/5](MAATSO10/TransferGeometry.lean) · [Strikte Obergrenze](MAATSO10/SharpStrict.lean). Die schärfere Ungleichung 4‖X∧X‖² ≤ 3D ist für alle reellen Vierformen in zehn Dimensionen in Lean bewiesen.

## Ursprüngliches Einfeldmodell

Der [Hauptsatz](MAATSO10/Main.lean) gilt für \(v,a,\lambda>0\) und \(\sqrt{14}/4<|b|/a<8/3\). Für die beschriebenen SO(10)-invarianten reellen Polynome ist der kleinste mögliche Grad **sechs**. Das gilt sowohl bei vorgeschriebener Hesse-Matrix am globalen Minimum als auch bei vorgeschriebenem Wert und allen Ableitungen bis Ordnung drei auf der gesamten Bahn.

Für alle hinreichend großen \(K>0\) hat \(\widehat V_6=V_0+(K/v^2)C^2\) exakt die einfache Bahn als globale Minimierermenge. Lean beweist die Existenz einer Schwelle, ohne einen konkreten Zahlenwert festzulegen.

## Einstieg für die Prüfung

1. [Ausgeschriebener Satz mit allen Parameterannahmen](MAATSO10/Paper.lean) und [kompakte Fassung](MAATSO10/Main.lean)
2. [Fortschrittsbericht zu den zehn Arbeitsschritten](docs/Fortschritt.md)
3. [Entsprechung von PDF, Rechenskripten und Lean](docs/PDF-Lean.md)
4. [Invariantenzählung](docs/Invariantenzahl.md), [Normalrichtungen](docs/Normalrichtungen.md) und [direkter Beweis der Normabschätzung](docs/Normabschaetzung.md)
5. [Geprüfte Satztypen](logs/statements.txt), [446 Axiomenabfragen](logs/axioms.txt) und [Zweitbuild](logs/rebuild.txt)
6. [Reichweite und offene Nebenfragen](docs/Offene-Lemmata.md)

Im Hauptsatz gibt es keine offenen Beweislücken. Das Projekt verwendet keine zusätzlichen Axiome und keine Beweisplatzhalter. Die Zuordnung zwischen mathematischem Text und formaler Aussage bleibt der fachlichen Prüfung zugänglich. Die nachfolgenden physikalischen Abschnitte des Papers liegen außerhalb des Hauptsatzes.

## Reproduktion

In der vorbereiteten lokalen Projektkopie genügt folgender Aufruf im Projektverzeichnis.

```sh
sh tools/check.sh
```

Das ZIP enthält Quelltexte, Manifest, Prüfprogramme, Berichte und Protokolle. Compiler und Paketcache liegen außerhalb des Archivs. Eine neue Installation benötigt Elan, Git, Python 3 und beim ersten Bezug von Lean und Mathlib einen Netzzugang. Für die optionale Neuerzeugung und die unabhängige Rangprüfung ist zusätzlich SymPy nötig. Getestet wurden Python 3.11.8 und SymPy 1.14.0. Nach dem Entpacken im Verzeichnis `MAAT-SO10-Lean` die folgenden Befehle ausführen. Die Prüfsummen beziehen sich auf den Auslieferungszustand. Beim Neubau werden Protokolle samt Laufzeiten neu geschrieben.

```sh
shasum -a 256 -c SHA256SUMS
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
python3 tools/regenerate.py
python3 tools/check_channel_ranks.py
python3 tools/benchmark.py
python3 tools/cayley_coordinates.py
```

`lean-toolchain` und `lake-manifest.json` fixieren die Versionen. Mathlib ist auf Commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` festgelegt. `tools/env.sh` bevorzugt die Installation in `.local/elan`, wenn sie vorhanden ist. Im ZIP greift das Skript auf Elan im Suchpfad zurück. Der erste Build kann wegen der exakten Summen mehrere Minuten dauern.

Für eine kurze Kontrolle in einer eigenen Lean-Datei nach dem Build genügen diese Zeilen.

```lean
import MAATSO10
#check MAAT.paper_v11
#print MAAT.theorem_one
#print axioms MAAT.theorem_one
#print axioms MAAT.paper_v11
```

Die Bibliothek hat 152 Fachmodule unter `MAATSO10/`. `MAATSO10.lean` importiert sie transitiv. `tools/check.sh` prüft die Quelltexte auf Platzhalter, baut die Bibliothek und kontrolliert die Abhängigkeiten der in `tools/Audit.lean` aufgelisteten Sätze. Voraussetzungen im **Typ** eines Satzes erkennt eine Axiomenliste allein nicht. Deshalb gibt `tools/Statements.lean` zusätzlich die Definitionen, den vollständigen Zieltyp und den Beweisterm des kompakten Hauptsatzes aus.

## Rechenzertifikate

`tools/rows.py` und `tools/probes.py` erzeugen Vorschläge für dünn besetzte Matrizen. `tools/wedge.py` erzeugt die expliziten Summen und Beweise für das äußere Produkt. `tools/encode.py` schreibt die wiederkehrenden Beweise für alternierende Tensoren vom Grad drei, vier und acht. `tools/diagrams.py` liefert die Summenbeweise für die Projektionen. Die 23 erzeugten Lean-Dateien liegen bei. `tools/regenerate.py` erzeugt alle 23 in einem temporären Verzeichnis neu und prüft sie auf Bytegleichheit. Ihre Beweise werden wie jeder andere Teil der Bibliothek durch Lean kontrolliert.

Für den Cayley-Zeugen steht zusätzlich eine langsame, direkte Summation ohne dünn besetzte Hilfstabellen zur Verfügung. Sie verwendet `decide +kernel` und kann getrennt übersetzt werden.

```sh
. ./tools/env.sh
lake env lean tools/Direct.lean
```

Das Paper und sein Supplement werden für den Build nicht benötigt. [Die Quellprüfsummen](docs/paper.sha256) beziehen sich auf die Originaldateien im Ordner `sources/`. Es wurden keine Dateien des Papers verändert.
