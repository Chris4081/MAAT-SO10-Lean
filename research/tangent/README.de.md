# Vier Fermionen in zehn Orbitalen · 25. Dezember 2026

[English](README.md) · [Mathematischer Leitfaden](GUIDE.md) · [Geprüfte Satztypen](audit/statements.txt) · [Lokales Prüfprotokoll](audit/README.md) · [Zurück zur Übersicht](../../README.de.md)

Wir betrachten reine, normierte Zustände von vier Fermionen. Wie rein kann der Zustand zweier Teilchen sein, wenn die Reinheit eines einzelnen Teilchens feststeht? Wir verwenden reduzierte Dichtematrizen mit Spur eins und schreiben $p_j=\mathrm{tr}(\gamma_j^2)$. Für $p_1=7/54$ setzen wir $q=972p_2$. **Lean beweist**

$$
89\le\max q<90{,}69808.
$$

Die 89 wird erreicht. Ob ein Zustand die 90 erreicht oder überhaupt die 89 übertrifft, bleibt offen. Die ursprünglichen Papers sind als historische Fassungen erhalten.

## Welche Annahmen gelten?

| Frage | Ergebnis | Beleg |
|---|---|---|
| Müssen die zehn Orbitale in fünf Paare zerfallen? | Für die obere Schranke sind alle 210 komplexen Amplituden zugelassen. | [`Seven.tensorMaximumTight`](Seven/GlobalBound.lean) |
| Woher stammt die 89? | Von zehn Paaramplituden hat eine den Wert $3/\sqrt{18}$, die neun anderen jeweils $1/\sqrt{18}$. Im Paarmodell ist das optimal. | [Paarbeweis](../../Fermion/FreeL/Complex.lean) |
| Wie wurde die frühere Obergrenze von 91,5475 verbessert? | Die Beweise kombinieren Besetzungsspektrum und Projektionen desselben Zustands. Die Zwischenstufen sind 91 und 90,7. | [Beweisweg mit Verweisen](GUIDE.md) |
| Was muss ein globaler Maximierer erfüllen? | Alle zulässigen Tangentialrichtungen einschließlich ihrer Mischterme müssen den gemeinsamen Krümmungstest bestehen. | [`FT.tensor_test`](proof/TTest.lean) |

## Was fehlt beim lokalen Beweis?

Sei $d$ der kleinste euklidische Abstand zur unitären Bahn des bekannten Paarzustands. [`FT.tensor_near`](proof/TConclusion.lean) zeigt **unter der Voraussetzung `FT.Entries`**

$$
d\le 1/10\ \Longrightarrow\ q+24d^2\le89,
\qquad
d\le 1/200\ \Longrightarrow\ q+47d^2\le89.
$$

[`FT.coefficients_iff`](proof/TRawStar.lean) führt diese Voraussetzung auf 22.155 Koeffizientenvergleiche je reellem und imaginärem Kanal zurück. Alle 44.310 Vergleiche lassen sich [extern exakt nachrechnen](checks/README.md). Der entsprechende Lean-Beweis steht aus. Die **globale** Schranke von 90,69808 ist davon unabhängig.

## Selbst prüfen

Im Hauptordner des Repositorys mit Git, Elan und Python 3.11 starten. Die erste Zeile prüft nur die [Quellliste](sources.txt) und die Importe. Für den Beweislauf folgen die beiden weiteren Zeilen.

```sh
python3 -B research/tangent/verify.py --plan
lake exe cache get
python3 -B research/tangent/verify.py -j 2
```

Der [Prüfer](verify.py) baut 446 zusätzliche und 251 gemeinsam genutzte Module in einem leeren Verzeichnis neu auf. Bei knappem Arbeitsspeicher reduziert `-j 1` die Zahl paralleler Prozesse. Danach prüft er die Axiome aller Deklarationen, vergleicht [20 Satztypen](audit/statements.txt) und lässt den Lean-Kernel die logischen Deklarationen erneut prüfen. Der [englische Einstieg](README.md) erläutert die Zählweise der 9.530 einzeln nachgeprüften Deklarationen.

Für die externen Kontrollen in einer eigenen Python-Umgebung ausführen.

```sh
python3 -m pip install -r research/tangent/checks/requirements.txt
python3 -B research/tangent/checks/run.py
```

Im GitHub-Workflow gehören die Lean-Beweise zu `FermionTangent` und die unabhängigen Rechnungen zu `calculations`. [Prüfstatus](../../VERIFICATION_STATUS.md) · [Offene Fragen](../../OPEN_PROBLEMS.md) · [KI-Unterstützung](../../AI_TRANSPARENCY.md)
