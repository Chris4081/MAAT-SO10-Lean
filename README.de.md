# MAAT-SO10-Lean

**Drei mathematische Fragen in Lean 4** · Christof Krieg · 25. Dezember 2026 · [English](README.md)

| Forschungsfrage | Ergebnis und Beweisstand | Einstieg in Lean | Paper | Offene Frage |
|---|---|---|---|---|
| Bestimmen lokale Messungen den Grundzustand eines SO(10)-Potentials? | Zwei Beispiele stimmen bis zur dritten Ableitung überein. Unter den Voraussetzungen des Papers ist Grad sechs minimal. **Formal bewiesen.** | [MAAT.paper_v11](MAATSO10/Paper.lean) | [Same Hessian, Different Ground States](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) | Bestimmt die Cayley-Richtung die globale Schwelle? |
| Wie rein kann ein Fermionenpaar bei $p_1=7/54$ sein? | **Global in Lean** gilt $89\le 972\max p_2<90{,}69808$. Im Fünf-Paare-Modell ist $89/972$ exakt. | [Globaler Satz](research/tangent/Seven/GlobalBound.lean) · [Lesehilfe](research/tangent/README.de.md) | [Exaktes Paarmaximum](output/pdf/02_Pair_Maximum.pdf) | Kann eine allgemeine Vierform $89/972$ übertreffen? |
| Wie nahe können zwei Pfaffian-Niveaus liegen? | Exaktes Gradientenprofil und minimaler projektiver Abstand für feste reelle oder komplexe schiefe Paarungen. **Formal bewiesen, mit eigenen Randsätzen.** | [FullPf.full_profile](ProjectionCompatibility/Exact.lean) · [Nullniveau](ProjectionCompatibility/Zero.lean) | [Exact Gradient Profiles](output/pdf/05_Pfaffian_Profiles.pdf) | Welche Rahmen erreichen Gleichheit? |

## Den SO(10)-Hauptsatz nachprüfen · 25. Dezember 2026

Die beiden Potentiale stimmen auf der Referenzbahn bis zur dritten Ableitung überein. Am Referenzpunkt hängt der Unterschied vierter Ordnung von der Richtung ab. Für dasselbe stabilisierende $K$ beträgt er entlang $(e_{1256}+e_{3456})/\sqrt{2}$ genau $216K$ und entlang $e_{5678}$ null. Hier stehen die [Voraussetzungen und Prüfschritte](verification/CONVENTIONS.md) sowie die [Lean-Aussagen mit Axiomen](verification/conventions.txt).

Die neuen Prüfungen erfassen die Gruppenwirkung, die Bahn der Minima und die Cayley-Koordinaten samt Vorzeichen. Die [Schranken im Zahlenbeispiel](MAATSO10/TwelveResult.lean) sind hinreichend. Ob die Cayley-Richtung die globale Schwelle bestimmt, [bleibt offen](OPEN_PROBLEMS.md).

## Vier Fermionen in zehn Orbitalen · 25. Dezember 2026

**Alle 210 komplexen Amplituden sind frei.** Wir fixieren die Einteilchenreinheit eines normierten reinen Zustands auf $p_1=7/54$. Ein bekannter Paarzustand erreicht $972p_2=89$. [`Seven.tensorMaximumTight`](research/tangent/Seven/GlobalBound.lean) beweist, dass das globale Maximum existiert und strikt unter $90{,}69808$ auf dieser Skala liegt. Ob es unter 90 liegt oder sogar genau 89 beträgt, ist offen.

Der [vollständige Tangentialtest](research/tangent/proof/TTest.lean) prüft notwendige Bedingungen an einen Maximierer. Für die zusätzliche [lokale Stabilitätsabschätzung](research/tangent/proof/TConclusion.lean) setzt Lean `FT.Entries` voraus. Die 44.310 Koeffizientenvergleiche sind [extern exakt geprüft](research/tangent/checks/README.md). Die globale Obergrenze ist unabhängig davon bewiesen.

[Deutscher Einstieg](research/tangent/README.de.md) · [Beweisweg](research/tangent/GUIDE.md) · [20 Satztypen und Axiome](research/tangent/audit/statements.txt)

### Frühere Abschätzungen · 24. Dezember 2026

**Zwischenstand.** Bei $p_1=7/54$ gilt für das uneingeschränkte Maximum $89\le972\max p_2<91{,}5475$. Die [Obergrenze](research/transfers/Joint/Second.lean) gilt für jeden normierten reinen Zustand von vier Fermionen in zehn Orbitalen. Alle 210 komplexen Amplituden sind frei. Der [Existenzbeweis](research/transfers/Joint/Maximum.lean) zeigt, dass ein Maximum existiert, und gibt ein Beispiel mit $89/972$. Auch die [Grenze von 91,885](research/transfers/Joint/First.lean) hat einen eigenen Beweis.

Die [Übersicht](research/transfers/README.de.md) erklärt die Beweise, die Gleichheitsfälle der affinen Schranke, die exakten Grenzen bis neun Orbitale, den lokalen Zweigwechsel und das Pfaffian-Massenkriterium. Der Zusatz hat einen [eigenen Prüflauf](research/transfers/verify.py).

Lässt sich eine hohe Zweiteilchenreinheit durch eine geeignete Wahl von vier Orbitalen ausschließen? **Ja, unter konkreten Bedingungen.** Bei Norm eins und $p_1=7/54$ genügt eine einzige Basis, die [fünf Massenobergrenzen und eine Projektionsbedingung](FermionGeometry/README.de.md) erfüllt. Dann gilt $972p_2\le90{,}99914$. Lean leitet die Schranke aus allen 210 komplexen Amplituden her und prüft, dass ein gemeinsamer unitärer Basiswechsel beide Reinheiten erhält. Ein Beispiel mit drei Termen verfehlt die Massenobergrenzen in jeder Basis. Der spätere globale Beweis kommt ohne diese Zusatzbedingungen aus.

[Lesehilfe und Gegenproben](FermionGeometry/README.de.md) · [Hauptsatz](FermionGeometry/Cut16.lean) · [Exakte Satztypen](verification/geometry/statements.txt) · [Prüfanleitung](verification/geometry/RUN.md)

## Projektionsverträglichkeit · 23. Dezember 2026

Wie weit muss sich eine normierte Matrix mindestens drehen, damit der Pfaffianbetrag einen zweiten vorgegebenen Wert erreicht? Ein einziger Kreisbogen liefert alle kürzesten Abstände. Bei mehr aktiven Spaltenpaaren als Zeilenpaaren scheitert eine feste lineare Reduktion auf eine quadratische Matrix derselben Zeilenzahl. Der [Dimensionssatz in Lean](ProjectionCompatibility/Obstruction.lean) beweist sogar, dass schon die Nullstellenentscheidung auf dem gesamten Matrizenraum mindestens Zeilenzahl mal Rang der Paarung an linearen Koordinaten benötigt.

[Eigenständige Bibliothek](ProjectionCompatibility/README.md) · [Deutscher Prüfbericht](papers/projection/AUDIT.de.md) · [Paper und Grafiken](papers/projection/README.md) · [Zuordnung zu Lean](papers/projection/CROSSWALK.md) · [Literaturvergleich](papers/projection/LITERATURE.md)

## Frühere Ergebnisse

* **22. Dezember** · [Fermionenrechnungen mit Beispielen](research/purity/README.de.md).
* **21. Dezember** · [Neun und zehn Orbitale](output/pdf/04_Nine_and_Ten.pdf) und [die vier Fermionenarbeiten](papers/README.md).
* **19. Dezember und früher** · [Forschungsverlauf, SO(10)-Voraussetzungen und Zitierhinweise](docs/Research-History.de.md). [Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25340168) archiviert die ursprüngliche Formalisierung. Für Erweiterungen die jeweilige Git-Version angeben.

## Die aktuelle Reinheitsschranke prüfen

Im Hauptordner mit Elan, Git und Python 3.11 ausführen. Der Prüfer baut die 697 Projektmodule in einem leeren Verzeichnis neu auf. Für einen schnellen Einstieg prüft `--plan` nur die Quellliste und Importstruktur.

```sh
lake exe cache get
python3 -B research/tangent/verify.py -j 2
```

[Anleitung und externe Gegenproben](research/tangent/README.de.md) · [Alle Prüfverfahren](REPRODUCIBILITY.md)

### Frühere Übertragung vom 24. Dezember separat prüfen

Nach dem Entpacken oder Klonen im Ordner mit `lakefile.toml` starten. Benötigt werden Elan, Git und Python 3.11. Der erste Lauf lädt Lean und die externen Pakete. Die Prüfung baut alle 251 benötigten Projektmodule aus den Quellen neu auf.

```sh
set -eu
lake exe cache get
reports=$(mktemp -d)
python3 -B research/transfers/verify.py --packages .lake/packages -j 2 \
  --report "$reports/transfers.txt" --full-report "$reports/full.txt"
tail -n +2 research/transfers/verification-full.txt > "$reports/expected.txt"
tail -n +2 "$reports/full.txt" > "$reports/actual.txt"
diff -u "$reports/expected.txt" "$reports/actual.txt"
```

Bei Erfolg meldet Lean über das Prüfprogramm 4.804 Deklarationen und 264 benannte Ergebnisse. Der Vergleich mit dem [vollständigen Protokoll](research/transfers/verification-full.txt) überspringt nur die Plattformzeile. Bei Übereinstimmung bleibt `diff` still. Die [deutsche Lesehilfe](research/transfers/README.de.md) führt zu beiden Beweisen und den offenen Fragen.

## Nur die Grundlagen der Fermionengeometrie prüfen

Lean und Mathlib sind auf v4.24.0 festgelegt. Die neue Fermionengeometrie benötigt nur Mathlib. Für die [Matrixbibliothek](papers/projection/README.md) gibt es eine eigene Anleitung.

```sh
lake exe cache get
lake build FermionGeometry
reports=$(mktemp -d)
python3 -B verification/geometry/check.py "$reports"
diff -u verification/geometry/types.txt "$reports/types.txt"
diff -u verification/geometry/statements.txt "$reports/statements.txt"
```

Für größere Builds gibt es eine [speicherschonende Anleitung](REPRODUCIBILITY.md). Der [Workflow](.github/workflows/verify.yml) trennt fünf Lean-Prüfungen und die externen Rechnungen. Standardziel bleibt `MAATSO10`. [Begutachtung](REVIEW.md) · [Beweisstand](VERIFICATION_STATUS.md) · [Offene Fragen](OPEN_PROBLEMS.md) · [KI-Einsatz](AI_TRANSPARENCY.md) · [Lizenzen](ATTRIBUTION.md)
