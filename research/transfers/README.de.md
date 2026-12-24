# Welche Aussagen folgen direkt aus einem Zustand?

[English](README.md) · [Lean-Protokoll](verification.txt) · [Zurück zum Projekt](../../README.de.md)

**24. Dezember 2026.** Eine skalare Rechnung kann richtig sein und trotzdem Voraussetzungen enthalten, die für eine beliebige Vierform noch niemand in Lean bewiesen hat. Dieser Zusatz schließt mehrere dieser Lücken. Die ursprünglichen Papers sind unverändert.

## Was Lean jetzt aus den Eingabedaten beweist

| Bereich | Ergebnis | Was offen bleibt |
|---|---|---|
| Zehn Orbitale | [CPair.unrestricted92](Global/Sharper.lean) beweist $972p_2<92$ für jeden normierten reinen Zustand mit $p_1=7/54$. Die 210 komplexen Amplituden sind frei. `real92` gilt für die reelle Einbettung. Auch die [frühere Grenze von 92,56](Global/Bound.lean) ist vollständig übertragen. | Die früheren Rechnungen zu 91,885 und 91,5475 haben weitere Voraussetzungen. Die globale 91 und das uneingeschränkte Maximum 89 sind offen. |
| Affine Schranke | [CPair.classification](Affine/Classification.lean) beweist $36p_2\le 1+20p_1$ einschließlich beider Richtungen der Gleichheitsklassifikation unter $U(10)$. Nur die Slater-Bahn und die Yang-Bahn erreichen die Gerade. | Die optimale Kurve zwischen den Endpunkten ist im Allgemeinen unbekannt. |
| Teilchen und Löcher | [ParticleHole.maximum](Holes/Maximum.lean) bestimmt für alle $2\le n\le d\le9$ den zulässigen Bereich von $p_1$ und das jeweils erreichte Maximum von $p_2$. Bei vier Teilchen, acht oder neun Orbitalen und $p_1=7/54$ ist es [genau $84/972$](Holes/Attain.lean). | Der Satz klassifiziert nicht alle Maximierer. Er verwendet die normierten Kontraktionsmatrizen des komplexen Fockraums. |
| Hesse-Matrix und Zweigwechsel | Der [lokale Zweigwechsel](Hessian/PairMatrices.lean) zweier stationärer Lösungen im Paarmodell und die [zweite Richtungsableitung](Hessian/Intrinsic.lean) im komplexen Raum sind bewiesen. Den Projektor auf die größten Eigenwerte konstruiert Lean bei einer strikten Lücke zwischen den beiden Gruppen. | Das volle Intervall des Papers, die Trägheit der Hesse-Matrix auf dem Tangentialraum und die Zuordnung aller Nullrichtungen zur Bahn bleiben offen. |
| Pfaffian-Massenkriterium | Das [Kriterium](Mass/General.lean) ist in allgemeinen reellen und komplexen Zeilenkoordinaten notwendig und hinreichend. Auch eine [separate feste Gruppe](Mass/Fixed.lean) ist erfasst. | Die freien Paare haben Einheitsstärke. Eine Realisierung durch denselben Fermionenzustand ist eine zusätzliche Bedingung. |

Die Zahl 92 bezeichnet eine strikte Obergrenze für $972p_2$. Der bekannte Wert 89 wird im Fünf-Paare-Modell erreicht. Es bleibt zu klären, ob sich außerhalb aller unitären Bilder dieser Familie ein höherer Wert erreichen lässt. Eine strengere bedingte Schranke gilt nur in dem jeweils angegebenen Teilbereich.

## Selbst prüfen

Im Stammverzeichnis des Projekts, mit der [festgelegten Lean-Version](../../lean-toolchain), Mathlib und Python 3.11

~~~sh
lake build FermionGeometry ProjectionCompatibility.Blocks ProjectionCompatibility.Completion \
  ProjectionCompatibility.Energy ProjectionCompatibility.Mass \
  FreeL.Regular Proof28.Purity SymCheck.Crossing SymCheck.LocalData
python3 -B research/transfers/verify.py -j 3 --report /tmp/transfer-check.txt
~~~

Der zweite Befehl kompiliert den Zusatz und vier ältere Zertifikatsmodule in einem leeren temporären Verzeichnis. Die bestehenden Bibliotheken und Mathlib dürfen bereits kompiliert sein. Bei wenig Arbeitsspeicher genügt `-j 1`. Die [englische Anleitung](README.md) erläutert den Quelltextvergleich und die Axiomenprüfung. Der Zusatz hat einen eigenen Prüflauf außerhalb der bisherigen Standardziele. Der [Workflow](../../.github/workflows/verify.yml) führt ihn im Anschluss an die Prüfung von `FermionGeometry` aus und vergleicht das Protokoll ab Zeile zwei. Die erste Zeile enthält die lokale Plattform.

Der [Prüflauf vom 24. Dezember](verification.txt) erfasste 86 neue und vier ältere Module mit insgesamt 1.358 Deklarationen. Für 159 benannte Ergebnisse enthält das Protokoll den Satztyp und die Axiome. Insgesamt kommen nur `propext`, `Classical.choice` und `Quot.sound` vor.

Die Arbeit wurde mit OpenAI ChatGPT und Codex entwickelt. Die [Satztypen](verification.txt) zeigen, welche Annahmen Lean tatsächlich verwendet. Die inhaltliche Zuordnung zu den Papers bleibt einer unabhängigen wissenschaftlichen Prüfung zugänglich.
