# Vier Fermionen in zehn Orbitalen

Christof Krieg · 20. Dezember 2026 · [English](README.md) · [Mathematische Details](Analysis.md) · [Hauptprojekt](../README.de.md)

Wir fixieren die Einteilchenreinheit $p_1=7/54$ und untersuchen die größtmögliche Zweiteilchenreinheit $p_2$. Beide reduzierten Dichtematrizen haben Spur eins. $L$ bezeichnet die Summe der vier größten natürlichen Besetzungen, also der vier größten Eigenwerte von $T=4\gamma_1$.

## Stand der Beweise

| Bereich | Ergebnis | Beleg |
|---|---|---|
| Vollständiger reeller Raum mit 210 Komponenten | $89/972\le \max p_2<118373/1215000$ | [Global.lean](SymCheck/Global.lean) |
| Zehn reelle Paaramplituden bei $L=8/3$ | $\max p_2=89/972$ | [Schranke](SymCheck/Endpoint.lean) und [erreichender Zustand](SymCheck/Attained.lean) |
| Stationäre Paarzustände | Gleiche Reinheit bei $L\approx2{,}562045564859208$, verschiedene Spektren | [Gleichungen](SymCheck/PairModel.lean) und [genaue Eingrenzung](SymCheck/LocalData.lean) |
| Zweite Variation bei festem $N,S,L$ | Beide Zustände sind lokal maximal bis auf Orbitalrotationen | [Analytischer Nachweis und Intervallrechnung](Analysis.md), außerhalb von Lean |
| Symmetrische Restmatrix | Alle fünf verschobenen Quadrate können gleichzeitig verschwinden | [Beispiel](SymCheck/Cycle.lean), [Matrixrest](SymCheck/Symmetric.lean) und [Parität](SymCheck/Joint.lean) |

**Das freie Maximum bleibt offen.** Für eine globale Reduktion müsste unter anderem gezeigt werden, dass ein Maximierer in Paarform existiert. Die beiden lokal maximalen Zweige schneiden sich unterhalb von $89/972$. Weitere stationäre Lösungen sind möglich.

## Reproduktion

Alle Befehle im Hauptverzeichnis des Repositorys ausführen. Die gespeicherten [116 zusätzlichen Axiomenabfragen](../logs/purity-axioms.txt) lassen sich mit Python 3 kontrollieren.

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_purity.py
```

Für den separaten Lean-Build mit Lean 4.24.0 und Mathlib gilt

```sh
. ./tools/env.sh
lake exe cache get
python3 tools/check_purity.py --live
```

Der letzte Befehl baut das zusätzliche Ziel `FermionPurity` mit [155 importierten Modulen](FermionPurity.lean) und führt die Axiomenabfragen erneut aus. Das bisherige Standardziel bleibt unverändert.

Der [Rechenlauf](reproduce.py) prüft in einem temporären Verzeichnis das ganzzahlige Zertifikat, die sechs erzeugten Lean-Dateien, die weiteren stationären Lösungen, die vier Matrizenarchive und 120 Störungen. Die zusätzliche Suche mit `--search` ist explorativ. Python ohne Optimierung starten. Getestet wurde CPython 3.11.8.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r Fermion/requirements.txt
.venv/bin/python Fermion/reproduce.py
```

[Referenzlauf](../logs/purity-computation.txt) · [Englische Übersicht und Beiträge](README.md#provenance-and-citation) · [Lizenz und Namensnennung](../ATTRIBUTION.md). Für diese Forschungserweiterung den verwendeten Git-Commit zitieren. Die DOI der ursprünglichen Version v1.0.1 bezeichnet den früheren Stand.
