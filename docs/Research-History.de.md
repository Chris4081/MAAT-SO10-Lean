**Lesestand vom 22. Dezember 2026.** Dieser Überblick bewahrt die damaligen Daten, Paper und Prüfwege. Zum [aktuellen Einstieg](../README.de.md).

# Same Hessian, Different Ground States

**Eine scharfe Gradschranke für SO(10)-Potentiale mit festen kubischen Kopplungen**

Christof Krieg · Unabhängiger Forscher, Deutschland · Preprint v1.1 · Lean 4.24.0 · Mathlib v4.24.0

[Paper (PDF)](../sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) · [Deutsche Lesehilfe](../sources/Krieg_Vierform_Lesehilfe_DE_v1.1_2026.pdf) · [Theorem 1 in Lean](../MAATSO10/Paper.lean) · [English](../README.md)

**Prüfung vom 22. Dezember 2026** · [Paper und Satztypen](../PAPER_LEAN_CROSSWALK.md) · [Gegenproben und Rundung auf S. 6](../MATHEMATICAL_AUDIT.md) · [Beweisstand](../VERIFICATION_STATUS.md) · [Neubau und Prüfpaket](../REPRODUCIBILITY.md) · [Offene Fragen](../OPEN_PROBLEMS.md) · [KI-Einsatz](../AI_TRANSPARENCY.md)

Können zwei Potentiale auf einer ganzen Symmetriebahn im Wert und in allen Ableitungen bis zur dritten Ordnung übereinstimmen, obwohl diese Bahn nur bei einem der beiden das globale Minimum bildet? **Ja.** Das Beispiel verwendet eine reelle Vierform in zehn Dimensionen mit 210 unabhängigen Komponenten.

Das [Zenodo-Archiv v1.0.1](https://doi.org/10.5281/zenodo.25340168) enthält die Formalisierung des ursprünglichen Papers. Der [frühere GitHub-Stand](https://github.com/Chris4081/MAAT-SO10-Lean/tree/0bc5c4419b66a1f99aa572967abf75cc9950d59e) enthält das Zweifeldmodell bis zur achten Bedingung. Diese Forschungsversion ergänzt die [neunte Bedingung](../docs/Nine.md), [zwei Skalierungsargumente](../docs/Ten.md), den [Dreischnitt](../docs/Eleven.md) und den [Vierschnitt](../docs/Twelve.md).

## Vier Fermionen · 22. Dezember 2026

Bei $p_1=7/54$ ergibt die neue analytische Herleitung für reelle und komplexe Zustände in zehn Orbitalen **$89 \le 972\max p_2 < 91{,}5475$**. Der [Lean-Satz](../research/purity/lean/FreshGlobal.lean) beweist die Obergrenze unter expliziten skalaren Voraussetzungen. In Lean fehlt noch die vollständige Herleitung dieser Voraussetzungen aus derselben beliebigen Vierform. Im [Fünf-Paare-Modell](../Fermion/FreeL/README.de.md) ist das Maximum exakt bekannt. Im gesamten Raum bleibt es offen.

Die [deutsche Lesehilfe mit Rechenbeispiel](../research/purity/README.de.md) führt von der [gemeinsamen Testform](../research/purity/notes/shared.md) über die [Bessel-Abschätzung](../research/purity/notes/bessel.md) und die [Spaltenverluste](../research/purity/notes/columns.md) zur [Polarform und zu Kandidat 7](../research/purity/notes/polar.md). Dessen Wert $91{,}00736635$ gilt im vereinfachten skalaren Modell. Eine zugehörige Vierform ist unbekannt.

**Prüfung.** Der [Workflow](../.github/workflows/verify.yml) prüft SO(10) und Fermionen in getrennten Jobs, führt die speicherintensivsten Rechnungen nacheinander aus und behält die gemeinsame Prüfung bei. Der Fermionen-Job baut zusätzlich [91 separate Module mit 276 benannten Axiomenabfragen](../research/purity/logs/lean.txt) und wiederholt die [Zertifikatsprüfungen und Feldtests](../research/purity/logs/calculations.txt). Die [Anleitung](../REPRODUCIBILITY.md) enthält alle Befehle. Der folgende Abschnitt dokumentiert die frühere Fassung der Ergänzung.

## Vier Fermionen · 21. Dezember 2026

**[Ergänzung zu Paper I · Neun und zehn Orbitale](../output/pdf/04_Nine_and_Ten.pdf)** · [Quellen und Prüfanleitung](../papers/addendum/README.md)

Wie verändert ein zusätzliches Orbital bei Einteilchenreinheit $p_1=7/54$ das Maximum der Zweiteilchenreinheit? Das neunte Orbital lässt es unverändert. Das zehnte erhöht es. Ob $89/972$ im gesamten Zehn-Orbital-Raum optimal ist, bleibt offen.

| Zustandsraum | Zweiteilchenreinheit | Nachweis |
|---|---|---|
| Acht oder neun Orbitale | $\max p_2=84/972$ | Analytischer Beweis und Gleichheitsfälle, [S. 1–3](../output/pdf/04_Nine_and_Ten.pdf) |
| Zehn Orbitale, reell oder komplex | $89/972 \le \max p_2 < 1157/12150$ | Analytische Geometrie und [bedingter skalarer Beweis in Lean](../papers/addendum/verification/Bound9256.lean) |
| Zehn Orbitale, reell, 210 Komponenten | $89/972 \le \max p_2 < 118373/1215000$ | Früherer [Lean-Beweis für den gesamten reellen Raum](../Fermion/SymCheck/Global.lean) |
| Fünf disjunkte Paare, reell oder komplex, bei freiem $L$ | $\max p_2=89/972$ | [Scharfes Paarmaximum in Lean](../Fermion/FreeL/README.de.md) |

Zur Ergänzung gehören [21 separate Axiomenabfragen](../papers/addendum/verification/logs/rebuild.txt). Die vollständige Formalisierung der geometrischen Herleitung der neuen Obergrenze steht noch aus.

**[Paper I v1.2 · vollständige Fassung](../output/pdf/01_Affine_Purity.pdf)** umfasst 15 Seiten. Die bisherigen Beweise, Abbildung 1 und Gleichungen (1)–(15) bleiben auf den Seiten 1–10. Auf den Seiten 11–15 folgen die verbesserte reelle Schranke, die Lösung im Paarmodell und zwei lokale Maxima bei zusätzlicher Besetzungsbedingung. [Seitenvergleich und Prüfungen](../papers/affine/README.md)

[Paper und Quellen](../papers/README.md) · [I · Affine Schranke](../output/pdf/01_Affine_Purity.pdf) · [II · Paarmaximum](../output/pdf/02_Pair_Maximum.pdf) · [III · Lokaler Zweigwechsel](../output/pdf/03_Local_Crossing.pdf)

Die [Phasenklassifikation und das Spektrum](../Fermion/Proof28/README.md) bestimmen die komplexen Paarmaximierer bis auf Orbitalwechsel. Die 59 zusätzlichen Satztypen sind im Prüfprotokoll enthalten.

**Der Beweis bestimmt jetzt auch $L$.** In der Paarfamilie beträgt die Summe der vier größten natürlichen Besetzungen an jedem Maximum $L=8/3$. Lean beweist das Maximum für [reelle](../Fermion/FreeL/Endpoint.lean) und [komplexe](../Fermion/FreeL/Complex.lean) Amplituden. Ob es für beliebige Vierfermionenzustände mit 210 Amplituden gilt, bleibt offen.

Bei festem $L$ lassen sich außerdem lokale Maxima vergleichen. Bei $L\approx 2{,}562045564859208$ haben [zwei stationäre Paarzustände](../Fermion/SymCheck/LocalData.lean) dieselbe Reinheit und verschiedene Besetzungsspektren. Die lokale Maximalität und der Zweigwechsel beruhen auf [separaten Intervallrechnungen und der zweiten Variation](../Fermion/Analysis.md). Die [Intervallprüfung aller 64 Blöcke](../Fermion/Window/README.md) gilt für $|L-2{,}562045564859|\le10^{-8}$.

Die Erweiterung wird mit `lake build FermionPurity` separat gebaut. Die [Anleitung](../Fermion/README.de.md#reproduktion) erklärt die 207 zusätzlichen Axiomenprüfungen, das rationale Zertifikat und die numerischen Tests. Die archivierte Version v1.0.1 bleibt unverändert.

## Theorem 1 im Preprint

Beim ursprünglichen Potential $V_0$ hat eine Cayley-Form eine niedrigere Energie als die Referenzbahn. Der Zusatz $(K/v^2)C^2$ mit der kubischen Invariante $C$ macht die Bahn für hinreichend großes $K$ zur genauen Menge aller globalen Minima. Der Wert und alle Ableitungen bis zur dritten Ordnung auf der Bahn bleiben dabei erhalten.

Unter den [fünf Parameterbedingungen](../MAATSO10/Paper.lean) auf Seite 2 ist **sechs der kleinstmögliche Polynomgrad**. Das gilt bereits bei vorgeschriebener Hesse-Matrix am Referenzminimum und ebenso bei vorgeschriebenem Wert und allen Ableitungen bis zur dritten Ordnung auf der gesamten Bahn.

## Forschungserweiterungen · 19. Dezember 2026

Der [Zweifeldsatz](../MAATSO10/HeavyJets.lean) konstruiert zwei Potentiale mit denselben inneren Symmetrien. Nach Minimierung über das schwere Feld $Y$ stimmen die reduzierten Potentiale auf der Referenzbahn bis zur dritten Ordnung überein. Nur bei einem der beiden vollständigen Potentiale bildet diese Bahn mit $Y=0$ die Menge der Grundzustände. Der [Prüfbericht](../docs/Symmetrie.md) erläutert den Unterschied zwischen den Ableitungen des vollständigen und des reduzierten Potentials.

### Festes Zahlenbeispiel

Die folgenden Schranken gelten für $v=1$, $\lambda=3$, $a=0{,}08355109347883612$ und $b=0{,}14786264428575807$. Im Zweifeldmodell kommen $M=6$ und $g=3$ hinzu.

| Modell | In Lean bewiesen | Offene Frage |
|---|---|---|
| Ein Feld mit konstantem $K$ | Für **$K \ge 0{,}0351$** ist die einfache Einheitsbahn genau die Menge aller Grundzustände. | Genügt $K=0{,}03$? |
| Zwei Felder mit Kopplung $\kappa$ | Für **$\kappa \ge 1{,}1575$** ist dieselbe Bahn bei $Y=0$ genau die Menge aller Grundzustände. | Bestimmt die Cayley-Gerade die globale Schwelle? |

[Lean-Beweise beider Schranken](../MAATSO10/TwelveResult.lean) · [Vergleich bei κ = 1/2 und κ = 4](../docs/Kappa4.md) · [Herleitung der Schwelle](../docs/KappaStar.md)

Für die [Schwelle auf der Cayley-Geraden](../MAATSO10/CayleyLine.lean) $\kappa_{\mathrm{C}}$ und die globale Schwelle $\kappa_*$ gilt

$$
0{,}76453729957994237228 < \kappa_{\mathrm{C}} \le \kappa_* < 1{,}1575,
\qquad \kappa_{\mathrm{C}} < 0{,}76453729957994237229.
$$

Bei $\kappa_*$ kommt [mindestens ein weiterer Grundzustand](../MAATSO10/ThresholdLaw.lean) hinzu. Die beiden Werte in der Tabelle sind hinreichend. Die genauen globalen Schwellen bleiben offen.

### Was die besseren Schranken ermöglicht

Die [zwölfte Bedingung](../docs/Twelve.md) betrachtet die vier kleinsten Eigenwerte von $T$. Für ihre Summe $H_4$ gilt in [Lean](../MAATSO10/CutWeights.lean) $W\le(11/5)NH_4$. Der [Ausschluss](../MAATSO10/TwelveChecks.lean) des früheren Spektrums mit $H_4=0{,}288$ gilt auch nach Skalierung. Ein weiterer negativer skalarer Versuch scheitert an einer zusätzlichen analytischen Blockschranke.

### Vier Fermionen in zehn Orbitalen

Die [reelle Äquivalenz](../MAATSO10/Fermion.lean) von $4W\le3D$ mit der linearen Reinheitsungleichung ist in Lean bewiesen. [Literatur und Prüfgrenzen](../docs/Fermion.md) sowie [Paper I](../output/pdf/01_Affine_Purity.pdf) behandeln die komplexe Erweiterung und Gleichheitsfälle analytisch. Die Neuheit ist offen.

Weitere Beweise behandeln den [Ausschlusssatz für innere Symmetrien](../MAATSO10/SymmetryMetric.lean), die [beiden Projektionsidentitäten](../MAATSO10/ChannelIdentities.lean) und die [geometrische Herleitung](../docs/Transfer.md) der Schranke $4\lVert X\wedge X\rVert^2\le 3D$ in zehn Dimensionen. Die Rangzahlen der Projektoren wurden separat rechnerisch geprüft.

## Einstieg für die Prüfung

1. [Ausgeschriebener Satz mit allen Parameterannahmen](../MAATSO10/Paper.lean) und [kompakte Fassung](../MAATSO10/Main.lean)
2. [Fortschrittsbericht zu den zehn Arbeitsschritten](../docs/Fortschritt.md)
3. [Entsprechung von PDF, Rechenskripten und Lean](../docs/PDF-Lean.md)
4. [Invariantenzählung](../docs/Invariantenzahl.md), [Normalrichtungen](../docs/Normalrichtungen.md) und [direkter Beweis der Normabschätzung](../docs/Normabschaetzung.md)
5. [Geprüfte Satztypen](../logs/statements.txt), [806 Axiomenabfragen](../logs/axioms.txt) und [Zweitbuild](../logs/rebuild.txt)
6. [Reichweite und offene Nebenfragen](../docs/Offene-Lemmata.md)

Im Hauptsatz gibt es keine offenen Beweislücken. Das Projekt verwendet keine zusätzlichen Axiome und keine Beweisplatzhalter. Die Zuordnung zwischen mathematischem Text und formaler Aussage bleibt der fachlichen Prüfung zugänglich. Die nachfolgenden physikalischen Abschnitte des Papers liegen außerhalb des Hauptsatzes.

## Reproduktion

Der [Prüfbericht vom 19. Dezember](../logs/primary.txt) zum bisherigen Build umfasst **205 Lean-Module** und **806 Axiomenabfragen**. Die beiden stufenweisen lokalen Builds nutzten getrennte Ausgabeverzeichnisse und dieselbe Werkzeugkette. Die [Kontrolle](../tools/check_audit.py) lässt ausschließlich `propext`, `Classical.choice` und `Quot.sound` zu. Welche Annahmen ein Satz voraussetzt, steht in seinem [Typ](../logs/statements.txt).

Für eine schnelle Kontrolle der Dateien, des gespeicherten Axiomenprotokolls und der rationalen Nachrechnung genügen im Projektverzeichnis die folgenden Befehle mit Python 3. Die Prüfsummen vor dem Neubau kontrollieren, da dieser Protokolle neu schreibt. Unter Linux funktioniert auch `sha256sum -c SHA256SUMS`.

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_audit.py
python3 tools/check_purity.py
python3 tools/check_seven.py
python3 tools/check_ninth.py
python3 -B tools/check_tenth.py
python3 -B tools/check_eleventh.py
python3 -B tools/check_twelfth.py
python3 -B tools/check_fermion.py  # NumPy
python3 Fermion/FreeL/reproduce.py
```

Für eine erneute Übersetzung der Beweise und eine neue Axiomenprüfung werden Elan und Git benötigt. Beim ersten Durchlauf lädt das Projekt Lean und Mathlib herunter.

```sh
. ./tools/env.sh
lake exe cache get
sh tools/check.sh
```

Die folgenden Zusatzprüfungen benötigen Python 3. Für die Neuerzeugung und die Rangprüfung ist zusätzlich SymPy nötig. Getestet wurden Python 3.11.8 und SymPy 1.14.0. Weitere Tests stehen im [Prüfleitfaden](../REVIEW.md).

```sh
python3 tools/regenerate.py
python3 tools/check_channel_ranks.py
python3 tools/benchmark.py
python3 tools/cayley_coordinates.py
python3 tools/check_transfer.py
python3 tools/check_six.py
```

`lean-toolchain` und `lake-manifest.json` fixieren die Versionen. Mathlib ist auf Commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` festgelegt. `tools/env.sh` bevorzugt die Installation in `.local/elan`, wenn sie vorhanden ist. Andernfalls greift das Skript auf Elan im Suchpfad zurück. Der erste Build kann wegen der exakten Summen mehrere Minuten dauern.

Für eine kurze Kontrolle in einer eigenen Lean-Datei nach dem Build genügen diese Zeilen.

```lean
import MAATSO10
#check MAAT.paper_v11
#print MAAT.theorem_one
#print axioms MAAT.theorem_one
#print axioms MAAT.paper_v11
```

`MAATSO10.lean` importiert alle Fachmodule unter `MAATSO10/` transitiv. `tools/check.sh` prüft die Quelltexte auf Platzhalter, baut die Bibliothek und kontrolliert die Abhängigkeiten der in `tools/Audit.lean` aufgelisteten Sätze. Voraussetzungen im **Typ** eines Satzes erkennt eine Axiomenliste allein nicht. Deshalb gibt `tools/Statements.lean` zusätzlich die Definitionen, den vollständigen Zieltyp und den Beweisterm des kompakten Hauptsatzes aus.

## Rechenzertifikate

`tools/rows.py` und `tools/probes.py` erzeugen Vorschläge für dünn besetzte Matrizen. `tools/wedge.py` erzeugt die expliziten Summen und Beweise für das äußere Produkt. `tools/encode.py` schreibt die wiederkehrenden Beweise für alternierende Tensoren vom Grad drei, vier und acht. `tools/diagrams.py` liefert die Summenbeweise für die Projektionen. Die 23 erzeugten Lean-Dateien liegen bei. `tools/regenerate.py` erzeugt alle 23 in einem temporären Verzeichnis neu und prüft sie auf Bytegleichheit. Ihre Beweise werden wie jeder andere Teil der Bibliothek durch Lean kontrolliert.

Für den Cayley-Zeugen steht zusätzlich eine langsame, direkte Summation ohne dünn besetzte Hilfstabellen zur Verfügung. Sie verwendet `decide +kernel` und kann getrennt übersetzt werden.

```sh
. ./tools/env.sh
lake env lean tools/Direct.lean
```

Das Paper und sein Supplement werden für den Build nicht benötigt. [Die Quellprüfsummen](../docs/paper.sha256) beziehen sich auf die Originaldateien im Ordner `sources/`. Es wurden keine Dateien des Papers verändert.

## Beiträge und Zitation

Christof Krieg initiierte die Studie im MAAT-Projekt. OpenAI Codex unterstützte Herleitungen, Literaturrecherche, Programmierung, interne Prüfungen und Redaktion und erstellte die Lean-Formalisierung. Maatis Cloud schlug die gemischte radiale Gegenprobe zum Vergleichspotential V+ vor und lieferte skalare Beweise und geometrische Argumente zur [sechsten](../docs/Six.md), [siebten](../docs/Seven.md), [neunten](../docs/Nine.md), [zehnten](../docs/Ten.md), [elften](../docs/Eleven.md) und [zwölften Bedingung](../docs/Twelve.md). Eine unabhängige fachliche Begutachtung steht aus.

- **Ursprüngliche Arbeit** — Christof Krieg (2026), *Same Hessian, Different Ground States*, Preprint v1.1. Die archivierte Formalisierung ist [MAAT-SO10-Lean v1.0.1](https://doi.org/10.5281/zenodo.25340168). [CITATION.cff](../CITATION.cff) und [.zenodo.json](../.zenodo.json) beschreiben diese Version.
- **Erweiterungen** — Bitte den tatsächlich verwendeten Forschungsstand angeben (`git rev-parse HEAD` im lokalen Repository). Die Zenodo-DOI oben bezeichnet die ursprüngliche Veröffentlichung.

Die Software steht unter der [MIT-Lizenz](../LICENSE). Für Paper, eigene Abbildungen, Lesehilfe und Dokumentation gilt [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Details zur Namensnennung](../ATTRIBUTION.md).
