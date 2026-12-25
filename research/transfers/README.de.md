# Welche Aussagen folgen direkt aus einem Zustand?

**Nachtrag vom 25. Dezember.** Für $p_1=7/54$ gilt jetzt [global $89\le 972\max p_2<90{,}69808$](../tangent/README.de.md). Diese Seite dokumentiert die frühere Beweisstufe.

[English](README.md) · [Lean-Protokoll](verification.txt) · [Zurück zum Projekt](../../README.de.md)

**24. Dezember 2026.** Eine skalare Rechnung kann richtig sein und trotzdem Voraussetzungen enthalten, die für eine beliebige Vierform noch niemand in Lean bewiesen hat. Dieser Zusatz schließt mehrere dieser Lücken. Die ursprünglichen Papers sind unverändert.

## Was Lean jetzt aus den Eingabedaten beweist

| Bereich | Ergebnis | Was offen bleibt |
|---|---|---|
| Zehn Orbitale | [CPair.unrestricted915475](Joint/Second.lean) und [CPair.unrestricted91885](Joint/First.lean) beweisen die beiden strikten Grenzen für beliebige normierte komplexe Zustände mit $p_1=7/54$. Die Sätze `real915475` und `real91885` erfassen die reelle Einbettung. | Ob ein Zustand $972p_2\ge91$ erreicht oder den Wert 89 übertrifft, bleibt offen. |
| Affine Schranke | [CPair.classification](Affine/Classification.lean) beweist $36p_2\le 1+20p_1$ einschließlich beider Richtungen der Gleichheitsklassifikation unter $U(10)$. Nur die Slater-Bahn und die Yang-Bahn erreichen die Gerade. | Die optimale Kurve zwischen den Endpunkten ist im Allgemeinen unbekannt. |
| Teilchen und Löcher | [ParticleHole.maximum](Holes/Maximum.lean) bestimmt für alle $2\le n\le d\le9$ den zulässigen Bereich von $p_1$ und das jeweils erreichte Maximum von $p_2$. Bei vier Teilchen, acht oder neun Orbitalen und $p_1=7/54$ ist es [genau $84/972$](Holes/Attain.lean). | Der Satz klassifiziert nicht alle Maximierer. Er verwendet die normierten Kontraktionsmatrizen des komplexen Fockraums. |
| Hesse-Matrix und Zweigwechsel | Der [lokale Zweigwechsel](Hessian/PairMatrices.lean) zweier stationärer Lösungen im Paarmodell und die [zweite Richtungsableitung](Hessian/Intrinsic.lean) im komplexen Raum sind bewiesen. Den Projektor auf die größten Eigenwerte konstruiert Lean bei einer strikten Lücke zwischen den beiden Gruppen. | Das volle Intervall des Papers, die Trägheit der Hesse-Matrix auf dem Tangentialraum und die Zuordnung aller Nullrichtungen zur Bahn bleiben offen. |
| Pfaffian-Massenkriterium | Das [Kriterium](Mass/General.lean) ist in allgemeinen reellen und komplexen Zeilenkoordinaten notwendig und hinreichend. Auch eine [separate feste Gruppe](Mass/Fixed.lean) ist erfasst. | Die freien Paare haben Einheitsstärke. Eine Realisierung durch denselben Fermionenzustand ist eine zusätzliche Bedingung. |

## Wie die beiden Schranken zustande kommen

Der [Existenzbeweis](Joint/Maximum.lean) liefert $89\le972\max p_2<91{,}5475$ für alle 210 komplexen Amplituden. Ein konkreter Zustand aus dem Paarmodell erreicht 89. Die obere Schranke benötigt keine Annahme über eine Paarstruktur, Stationarität oder eine Lücke im Spektrum.

* **91,885.** Dieselbe äußere Richtung begrenzt zwei Projektionen. Damit lässt sich der [frühere skalare Schluss](../purity/lean/Finish.lean) auf den tatsächlichen Zustand anwenden.
* **91,5475.** Ein Gegenbeispiel würde für die vier größten Besetzungen eine Summe von [mindestens 2,5879](Range91/Strong.lean) erzwingen. Bereits ab 2,584 führen [zwei gemeinsam abgeschätzte Beiträge](BFProj/Coupled.lean) zum [Widerspruch](Joint/Supports.lean).

Dieser zweite Weg umgeht eine ältere Zwischenannahme. Ein [skalares Gegenbeispiel](Joint/Separation.lean) zeigt, warum sich die alte und die neue Bedingung nicht gleichsetzen lassen. Die [ausführliche Herleitung](Joint/README.md) trennt diese Gegenprobe von den Aussagen über physikalische Zustände.

## Selbst prüfen

Im Stammverzeichnis des Projekts, mit der [festgelegten Lean-Version](../../lean-toolchain), Mathlib und Python 3.11

~~~sh
lake build FermionGeometry ProjectionCompatibility.Blocks ProjectionCompatibility.Completion \
  ProjectionCompatibility.Energy ProjectionCompatibility.Mass \
  FreeL.Regular Proof28.Purity SymCheck.Crossing SymCheck.LocalData SymCheck.Attained
python3 -B research/transfers/verify.py -j 3 --report /tmp/transfer-check.txt
~~~

Der zweite Befehl kompiliert den Zusatz und sieben ältere Zertifikatsmodule in einem leeren temporären Verzeichnis. Die bestehenden Bibliotheken und Mathlib dürfen bereits kompiliert sein. Bei wenig Arbeitsspeicher genügt `-j 1`. Die [englische Anleitung](README.md) erläutert den Quelltextvergleich und die Axiomenprüfung. Der Zusatz hat einen eigenen Prüflauf außerhalb der bisherigen Standardziele. Der [Workflow](../../.github/workflows/verify.yml) führt ihn im Anschluss an die Prüfung von `FermionGeometry` aus und vergleicht das Protokoll ab Zeile zwei. Die erste Zeile enthält die lokale Plattform.

Wer alle lokalen Abhängigkeiten aus den Quellen prüfen möchte, kann mit einem vorbereiteten externen Mathlib-Paketverzeichnis direkt diesen Befehl ausführen

~~~sh
python3 -B research/transfers/verify.py --packages .lake/packages -j 3 \
  --report /tmp/transfer-check.txt --full-report /tmp/transfer-full.txt
~~~

Die [exakte Gegenrechnung zu den Dichtematrizen](Joint/check_traces.py) läuft mit `python3 -B research/transfers/Joint/check_traces.py`. Die [Rekonstruktion der drei Spektralzertifikate](Range91/reconstruct.py) setzt zusätzlich SymPy voraus. Beide Prüfungen sind unabhängig vom Lean-Beweis.

Der [Prüflauf vom 24. Dezember](verification.txt) erfasste 128 Zusatzmodule und sieben frühere Module mit 1.703 Deklarationen und 256 benannten Ergebnissen. Mit den lokalen Abhängigkeiten umfasste der [Neuaufbau](verification-full.txt) aus dem frisch entpackten Archiv 251 Module, 4.804 Deklarationen und 264 benannte Ergebnisse. Insgesamt kommen nur `propext`, `Classical.choice` und `Quot.sound` vor.

Die Arbeit wurde mit OpenAI ChatGPT und Codex entwickelt. Die [Satztypen](verification.txt) zeigen, welche Annahmen Lean tatsächlich verwendet. Die inhaltliche Zuordnung zu den Papers bleibt einer unabhängigen wissenschaftlichen Prüfung zugänglich.
