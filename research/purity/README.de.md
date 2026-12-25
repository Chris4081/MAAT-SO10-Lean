# Vier Fermionen in zehn Orbitalen

**Nachtrag vom 25. Dezember.** Für $p_1=7/54$ gilt jetzt [global $89\le 972\max p_2<90{,}69808$](../tangent/README.de.md). Diese Seite dokumentiert die frühere Beweisstufe.

Christof Krieg · 22. Dezember 2026 · [English and formal hypotheses](README.md) · [Hauptprojekt](../../README.de.md) · [Ergänzung zu Paper I](../../output/pdf/04_Nine_and_Ten.pdf)

## Welche Frage wollen wir beantworten?

Vier Fermionen bilden zusammen einen reinen Quantenzustand. Betrachtet man nur ein Teilchen oder ein Paar, erhält man jeweils eine reduzierte Dichtematrix $\gamma_k$ mit Spur eins. Ihre Reinheit $p_k=\mathrm{tr}(\gamma_k^2)$ ist die Summe der Quadrate ihrer Eigenwerte.

Wir halten die Einteilchenreinheit bei $p_1=7/54$ fest. Wie groß kann dann die Reinheit $p_2$ eines Paars werden? Zehn Orbitale ergeben $\binom{10}{4}=210$ mögliche Viererbesetzungen. Im Fünf-Paare-Modell werden die Orbitale zuerst zu fünf festen Paaren gruppiert. Jeder Basiszustand besetzt genau zwei dieser Paare. Das lässt $\binom{5}{2}=10$ Amplituden übrig. Damit lässt sich das eingeschränkte Problem vollständig lösen.

| Welche Zustände sind zugelassen? | Ergebnis auf der Skala $972p_2$ | Was ist geprüft? |
|---|---|---|
| Fünf feste Paare, reell oder komplex | Maximum $89$ | [Exakter Beweis im Paarmodell](../../Fermion/FreeL/README.de.md) |
| Alle 210 reellen Amplituden | Maximum mindestens $89$, kleiner als $94{,}6984$ | [Lean-Satz im reellen Koordinatenraum](../../Fermion/SymCheck/Global.lean) |
| Alle 210 reellen oder komplexen Amplituden | Mindestens $89$, kleiner als $91{,}5475$ | Seit 24. Dezember [vollständiger Lean-Beweis](../transfers/README.de.md) über eine stärkere Besetzungsabschätzung. Der [frühere skalare Beweis](lean/FreshGlobal.lean) bleibt an seine Voraussetzungen gebunden. |

Die Zahl $89$ ist erreichbar. Ob ein allgemeiner Zustand sie übertreffen kann, bleibt offen.

## Ein Beispiel zum Nachrechnen

Für eine normierte Vierform $X$ misst $W=\lVert X\wedge X\rVert^2$ das Normquadrat ihres äußeren Quadrats. Die [Ergänzung zu Paper I, Gl. (1)](../../output/pdf/04_Nine_and_Ten.pdf) liefert bei festem $p_1=7/54$ die Umrechnung

$$
972p_2=58+27W .
$$

Setzt man $W=31/27$ ein, erhält man $58+31=89$. Die neue Rechnung gibt unter ihren Voraussetzungen $W<497/400$. Daraus folgt $58+27\cdot497/400=91{,}5475$ als strikte Obergrenze auf derselben Skala. Um zur Reinheit selbst zurückzukehren, teilt man durch 972.

**Warum Kandidat 7 interessant ist.** Wir behalten nur bestimmte Zahlen aus einer Vierform, etwa Besetzungen und Normen. Jede tatsächliche Vierform muss die daraus abgeleiteten Bedingungen gemeinsam erfüllen. Beim Rückweg kann Information fehlen. [Kandidat 7](lean/Seventh.lean) erfüllt die dort festgelegten Tests mit $W=1{,}22249505$, also einem Wert von $91{,}00736635$. Die Tests allein können daher keine Obergrenze unter 91 liefern. Ob sich alle diese Zahlen gleichzeitig aus einer Vierform gewinnen lassen, ist unbekannt. Die [zusätzliche Prüfung der Orientierung](lean/Window7.lean) engt die Möglichkeiten unter weiteren Voraussetzungen ein.

## Wo setzt die nächste Prüfung an?

1. [Gemeinsame Projektionen](notes/projections.md), [verschwindender Mischterm](notes/zero.md) und [positiver Mischterm](notes/positive.md) erklären die Vorarbeiten vom 21. Dezember. Der Buchstabe $v$ bezeichnet hier die Norm eines Teils von $X\wedge X$.
2. [Eine gemeinsame Testform](notes/shared.md) und [die Bessel-Abschätzung](notes/bessel.md) zeigen, wie zwei Beiträge voneinander abhängen. Abschnitt 7 der zweiten Notiz enthält die neue Obergrenze. Sie folgt unabhängig vom Ausschluss einzelner Kandidaten.
3. [Vier Spalten](notes/columns.md) und [die Polarform](notes/polar.md) behandeln die Kandidaten 5 bis 7. Welche Werte feststehen und welche verändert werden dürfen, ist für jeden Ausschluss entscheidend.

Für die formale Prüfung lohnt es sich, [FreshCap.scalar_cap](lean/FreshGlobal.lean) direkt mit der [Liste seiner Voraussetzungen](README.md#how-to-review-the-bound) zu vergleichen. Zum Beispiel muss **derselbe Restwert** $R$ gleichzeitig drei Projektionstests bestehen. Drei separat gefundene Werte würden diesen Schritt offenlassen. Auch $W-v^2\le31/27$ ist eine Eingabe des [gemeinsamen Systems](lean/Support91.lean). Die vollständige Ableitung aller Eingaben dieses älteren Systems aus demselben Zustand steht in Lean noch aus. Der [neue Beweis](../transfers/Joint/Second.lean) benötigt diese zusätzliche Schranke nicht.

## Wie kann ich die Rechnungen wiederholen?

[Einrichtung und vollständige Anleitung](../../REPRODUCIBILITY.md) · [Befehle für diese Erweiterung](README.md#reproduce-from-the-repository-root)

Nach der Einrichtung im Hauptverzeichnis des Repos ausführen. Für den zweiten Befehl müssen die [Python-Pakete](../../Fermion/requirements.txt) installiert sein.

```sh
python3 -B research/purity/verify.py --jobs 2
python3 -B research/purity/reproduce.py --fields
```

Der erste Befehl baut die 91 Module in einem leeren Verzeichnis und prüft die [276 benannten Axiomenabfragen](logs/lean.txt). Der zweite erzeugt die Zertifikate neu und führt auch [numerische Gegenproben](logs/calculations.txt) durch. Die numerischen Tests können Fehler aufzeigen. Eine allgemeine Aussage benötigt einen Beweis.

Die Texte, Programme und Rechnungen entstanden mit Unterstützung von ChatGPT und Codex. [Namensnennung und Lizenzen](../../ATTRIBUTION.md) · [Offene Beweisschritte](../../OPEN_PROBLEMS.md)
