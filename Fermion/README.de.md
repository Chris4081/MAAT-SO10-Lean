# Vier Fermionen in zehn Orbitalen

Christof Krieg · 20. Dezember 2026 · [Paper I–III](../papers/README.md) · [English](README.md) · [Mathematische Details](Analysis.md) · [Hauptprojekt](../README.de.md)

Wir fixieren die Einteilchenreinheit $p_1=7/54$ und untersuchen die größtmögliche Zweiteilchenreinheit $p_2$. Beide reduzierten Dichtematrizen haben Spur eins. $L$ bezeichnet die Summe der vier größten natürlichen Besetzungen, also der vier größten Eigenwerte von $T=4\gamma_1$.

## Stand der Beweise

**[24. Dezember 2026 · Vollständiger geometrischer Beweis](../research/transfers/README.de.md)** Bei Norm eins und $p_1=7/54$ gilt $89\le972\max p_2<91{,}5475$ im komplexen Gesamtzustandsraum. Der Beweis verwendet zwei gekoppelte Zeilenabschätzungen. Die Bestimmung des genauen Maximums bleibt offen.

**[22. Dezember 2026 · Neue Rechnungen](../research/purity/README.de.md)** Bei gleichem $p_1$ ergibt die neue analytische Herleitung $972\max p_2<91{,}5475$. [FreshCap.scalar_cap](../research/purity/lean/FreshGlobal.lean) setzt geometrische Eingaben voraus. Die 91 zusätzlichen Module werden [separat geprüft](../research/purity/verify.py). Kandidat 7 erfüllt ein skalares Bedingungssystem.

**[Ergänzung vom 21. Dezember 2026](../output/pdf/04_Nine_and_Ten.pdf)** Die engere Schranke $89/972\le\max p_2<1157/12150$ gilt nach der analytischen Herleitung für zehn Orbitale über beiden Zahlkörpern. Der [separate Lean-Nachweis](../papers/addendum/README.md) setzt sechs geometrische Bedingungen voraus. Die folgende Tabelle dokumentiert die Ergebnisse der bisherigen Bibliothek `FermionPurity`.

| Bereich | Ergebnis | Beleg |
|---|---|---|
| Vollständiger reeller Raum mit 210 Komponenten | $89/972\le \max p_2<118373/1215000$ | [Global.lean](SymCheck/Global.lean) |
| Zehn reelle oder komplexe Amplituden auf fünf disjunkten Orbitalpaaren bei freiem $L$ | $\max p_2=89/972$, im Gleichheitsfall folgt $L=8/3$ | [Beweis und Zertifikat](FreeL/README.de.md), [reeller](FreeL/Endpoint.lean) und [komplexer Satz](FreeL/Complex.lean) |
| Früheres Ergebnis bei festem $L=8/3$ für reelle Amplituden | $\max p_2=89/972$ | [Schranke](SymCheck/Endpoint.lean) und [erreichender Zustand](SymCheck/Attained.lean) |
| Stationäre Paarzustände | Gleiche Reinheit bei $L\approx2{,}562045564859208$, verschiedene Spektren | [Gleichungen](SymCheck/PairModel.lean) und [genaue Eingrenzung](SymCheck/LocalData.lean) |
| Zweite Variation bei festem $N,S,L$ | Beide Zustände sind lokal maximal bis auf Orbitalrotationen | [Analytischer Nachweis und Intervallrechnung](Analysis.md), außerhalb von Lean |
| Symmetrische Restmatrix | Alle fünf verschobenen Quadrate können gleichzeitig verschwinden | [Beispiel](SymCheck/Cycle.lean), [Matrixrest](SymCheck/Symmetric.lean) und [Parität](SymCheck/Joint.lean) |

Die [Phasenklassifikation und das Spektrum](Proof28/README.md) bestimmen die komplexen Paarmaximierer bis auf Orbitalwechsel. Die 59 zusätzlichen Satztypen sind im Prüfprotokoll enthalten.

**Das Maximum im gesamten Raum mit 210 Amplituden bleibt offen.** Ein Nachweis, dass sich mindestens ein globaler Maximierer in Paarform schreiben lässt, würde die Lücke schließen. Die obere Schranke für den reellen Raum lässt sich aus dieser Rechnung allein nicht auf den gesamten komplexen Raum übertragen. Die beiden lokal maximalen Zweige schneiden sich unterhalb von $89/972$. Weitere stationäre Lösungen sind möglich.

## Gleichheit und Abstand zum Maximum in der Paarfamilie

Jede der zehn Amplituden $x_e$ steht für eine Kante zwischen zwei der fünf Paare. Der positive Vektor $(3,1,1,1,1,1,1,1,1,1)/\sqrt{18}$ erreicht das Maximum. Jeder Maximierer hat bis auf Umnummerierung dieselben Beträge. Die relativen Phasen spielen dabei eine Rolle. Für $y_e=|x_e|^2$ beweist Lean die [reelle](FreeL/Quantitative.lean) und [komplexe](FreeL/Support.lean) Abschätzung

$$
\sum_e [(18y_e-1)(2y_e-1)]^2 \le 9720\left(\frac{89}{972}-p_2\right).
$$

Jede fehlende Kante kostet mindestens $1/9720$ an Reinheit. Die [Beweisanleitung](FreeL/README.de.md) erklärt die Quadratsumme und die separate exakte Prüfung der Zuordnung zum Modell mit zehn Orbitalen.

## Reproduktion

Alle Befehle im Hauptverzeichnis des Repositorys ausführen. Die gespeicherten [207 zusätzlichen Axiomenabfragen](../logs/purity-axioms.txt) lassen sich mit Python 3 kontrollieren.

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_purity.py
python3 Fermion/FreeL/reproduce.py
```

Für den separaten Lean-Build mit Lean 4.24.0 und Mathlib gilt

```sh
. ./tools/env.sh
lake exe cache get
python3 tools/check_purity.py --live
```

Der letzte Befehl baut das zusätzliche Ziel `FermionPurity` mit [187 importierten Modulen](FermionPurity.lean) und führt die Axiomenabfragen erneut aus. Er vergleicht auch die [32 Satztypen für freies $L$](../logs/purity-free-types.txt) mit der aktuellen Lean-Ausgabe. Das bisherige Standardziel bleibt unverändert.

Der [Rechenlauf](reproduce.py) prüft zuerst den [Beweis bei freiem $L$](FreeL/reproduce.py) samt exakter Hesse-Matrix im Tangentialraum. Für den Zweigwechsel prüft er anschließend in einem temporären Verzeichnis das ganzzahlige Zertifikat, die sechs erzeugten Lean-Dateien, die weiteren stationären Lösungen, die vier Matrizenarchive und 120 Störungen. Die zusätzliche Suche mit `--search` ist explorativ. Python ohne Optimierung starten. Getestet wurde CPython 3.11.8.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r Fermion/requirements.txt
.venv/bin/python Fermion/reproduce.py
```

[Referenzlauf](../logs/purity-computation.txt) · [Englische Übersicht und Beiträge](README.md#provenance-and-citation) · [Lizenz und Namensnennung](../ATTRIBUTION.md). Für diese Forschungserweiterung den verwendeten Git-Commit zitieren. Die DOI der ursprünglichen Version v1.0.1 bezeichnet den früheren Stand.
