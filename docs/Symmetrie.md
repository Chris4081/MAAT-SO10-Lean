# Was entscheidet die Symmetrie über den Grundzustand?

**Prüfbericht vom 19. Dezember 2026** · Forschungszweig `research/symmetry` · Lean 4.24.0 und Mathlib v4.24.0

Zwei Modelle mit je zwei reellen Vierformen können **dieselben inneren Symmetrien und dieselben lokalen Daten des statisch reduzierten Potentials bis Ordnung drei** besitzen, während dieselbe Referenzkonfiguration in einem Modell global minimiert und im anderen eine tiefere Konkurrenz hat. Die Aussage gilt für die unten quantifizierte Familie. Der [Nachtrag zum festen Zahlenbeispiel](Kappa4.md) schließt den Beweis für M = 6, g = 3 und κ = 4.

[Formaler Hauptsatz](../MAATSO10/HeavyJets.lean) · [Axiomenabfragen](../logs/axioms.txt) · [Definitionen und Satztypen](../logs/statements.txt) · [English guide](Symmetry.md)

## 1. Was in den Beweis eingeht

Für reelle Vierformen $X,Y\in\Lambda^4\mathbb R^{10}$ mit orthonormaler aufsteigender Basis seien $N(X)=\|X\|^2$, $C=\mathrm{tr}\thinspace Q^3$, $U=\nabla C/6$ und $P=6N^2-\mathrm{tr}\thinspace Q^4$. Das Projekt verwendet die 210 unabhängigen Koordinaten von [Four.lean](../MAATSO10/Four.lean). Es gilt

$$
V_0(X)=\lambda(N(X)-v^2)^2+aP(X)+bvC(X),
\qquad
E_\kappa=V_0+\tfrac12\|MY-gU(X)\|^2+\tfrac\kappa2\langle X,Y\rangle^2 .
$$

Die Symmetrien betreffen den gesamten reellen Feldraum, bei festen Kopplungen und kanonischer kinetischer Energie. Ihre Wirkung darf zunächst beide Felder mischen. Die Gruppe eines ausgewählten Vakuums ist eine andere Frage.

## 2. Zuordnung zum Manuskript

| Stelle der Entwürfe 0.1 | In Lean geprüft | Reichweite |
|---|---|---|
| Symmetrienotiz S. 2, Proposition 1 | [kinetic_no_go](../MAATSO10/SymmetryMetric.lean), [no_go](../MAATSO10/Symmetry.lean) | Differenzierbare Feldtransformationen mit differenzierbarer Umkehrabbildung und erhaltener kinetischer Metrik. Alternativ direkt jede surjektive globale Isometrie. |
| S. 2, unabhängige Variation | [genuine_detuning und determinant_gap](../MAATSO10/Symmetry.lean) | Jede positive Verschiebung verändert das Potential tatsächlich und bricht die Koeffizientenrelation. |
| S. 5–6, Operatoren | [L_planes und R_compression](../MAATSO10/ChannelRotation.lean), [commute und orthogonal…](../MAATSO10/ChannelProjection.lean) | Gemeinsame Eigenräume und ihre orthogonalen Projektionen. Die Zahlen im Index bezeichnen die Ränge der begleitenden Matrixrechnung. |
| S. 5, Gl. (4), beide Zeilen | [P_channels, U_channels, gradient_channels](../MAATSO10/ChannelIdentities.lean) | Alle reellen Vierformen. Keine Interpolation aus einzelnen Testfeldern als Annahme. |
| S. 7, positive Gewichte | [retune](../MAATSO10/ChannelIdentities.lean), [admissible_iff](../MAATSO10/ChannelUniqueness.lean) | Die reelle Polynomidentität und das genaue offene Intervall positiver Gewichte. |
| Schweres Feld S. 3 | [square und lower](../MAATSO10/HeavyReduction.lean) | Exakte statische Elimination samt Restterm, ohne Abbruch der Reihenentwicklung. |
| Schweres Feld S. 5 | [benchmark](../MAATSO10/SymmetryFamily.lean), [low_benchmark](../MAATSO10/HeavyReduction.lean) | Gleiche Symmetrien und ein alternativer strikter Zeuge bei $\kappa=1/2$. Die globale Aussage bei $\kappa=4,\ g=3,\ M=6$ folgt aus [ground_four](../MAATSO10/BenchmarkGlobal.lean). |
| Erweiterung über die Entwürfe hinaus | [separation](../MAATSO10/HeavyGround.lean) und [same_symmetry_same_light_jet](../MAATSO10/HeavyJets.lean) | Gemeinsame Symmetrien und reduzierte Ableitungen bei unterschiedlicher globaler Minimalität für eine ganze Familie. |

### Warum die Kopplungsrelation frei bleibt

Die quadratische Form in $Y$ und $U$ hat nach Abzug der vorgegebenen Basis die Koeffizienten $(p,q,r)=(M^2,Mg,g^2)$. Der Term $\delta\|U\|^2/2$ verschiebt allein $r$. Damit wird $pr-q^2=M^2\delta$. Für $a,\lambda,M,g>0$, $\kappa\ge0$ und jedes reelle $\delta$ bleiben sämtliche ursprünglichen Symmetrien erhalten. Für diese Implikation dürfen $v,b$ beliebig reell sein. Die Erhaltung ist eine Inklusion. Eine mögliche Vergrößerung der Gruppe wird hier nicht ausgeschlossen.

Der [Metrikbeweis](../MAATSO10/SymmetryMetric.lean) benutzt den Mittelwertsatz entlang einer Strecke für die Transformation und ihre Umkehrung. Das vermeidet einen Wechsel zur falschen Supremumsnorm. Der [Ursprungsbeweis](../MAATSO10/SymmetryOrigin.lean) verwendet eine beschränkte Niveaumenge, Vorzeichenwechsel und ein Supremum. Danach trennen die quadratischen Terme die beiden Feldnormen. Aus der gemischten kubischen Kopplung folgt die Transformation von $U$. Die vollständige Klassifikation der Gruppe wird dafür nicht gebraucht.

Für positive $\kappa$ gilt sogar eine Äquivalenz. Bei festen übrigen Parametern erhält jede Symmetrie auch $\langle X,Y\rangle^2$ separat. Damit ist die Menge der Symmetrietransformationen für **alle** $\kappa>0$ identisch. Der Rückschluss von $\kappa=0$ auf positive Werte ist kein Teil des Satzes.

## 3. Warum die beiden Identitäten belastbar sind

Die zwei alternierenden Viererblöcke sind unter Blocktausch symmetrisch. Der Operator $L$ summiert paarweise Rotationen über Koordinatenebenen. $R$ ist der Zweierplatztausch mit orthogonaler Rückprojektion und Faktor 36. Die Eigenwertpaare $(L,R)$ lauten $(2,-6)$, $(6,-6)$ und $(16,36)$. Für jeden Projektor nimmt Lean die Summe der Quadrate auf geordneten Indizes und dividiert durch $(4!)^2=576$. Die Identitätsabbildung liefert damit $N^2$.

$$
\begin{aligned}
 P &=10J_{5940}+18J_{2100}+10J_{45},\\
 \|U\|^2 &=-\tfrac{15}{4}J_{5940}+\tfrac{45}{4}J_{2100}+75J_{45},\\
 70J_{45}&=\|X\wedge X\|^2,\qquad
 D=5J_{5940}+9J_{2100}+40J_{45}.
\end{aligned}
$$

[Der Generator](../tools/diagrams.py) schlägt Umindizierungen, Vorzeichen und rationale Koeffizienten für neun Kontraktionen vor. Lean prüft die Summen, die Zerlegung des Skalarprodukts und die Wirkung von $L,R$. Für jeden ausgewählten Projektor prüft Lean, dass sein Bild im gewünschten Eigenraum liegt und der Rest dazu orthogonal ist. Die Richtigkeit der externen Matrixrechnung wird dabei nicht vorausgesetzt.

Die drei Funktionen $J$ sind auf den reellen Eingaben linear unabhängig. Die Koeffizienten sind deshalb in genau dieser Basis eindeutig. Das bedeutet noch keine physikalische Auswahl der Basisgewichte. Für die Verschiebung lauten sie

$$
\left(10a-\tfrac{15}{8}\delta,\quad18a+\tfrac{45}{8}\delta,\quad10a+\tfrac{75}{2}\delta\right).
$$

Für $a>0$ sind alle drei genau dann positiv, wenn $-4a/15<\delta<16a/3$. Dieses Intervall betrifft **die Gewichte**. Es ist keine Stabilitätsschwelle für $K$.

## 4. Ein Satz über zwei Potentiale

Setze $d=M^2+\kappa N(X)$. Das Minimum bei festem $X$ liegt bei

$$
Y_*=\frac{g}{M}\left(U-\frac{\kappa C}{2d}X\right),\qquad
W_\kappa(X)=V_0(X)+\frac{\kappa g^2}{8d}\,C(X)^2.
$$

Mit $w=Y-Y_*$ ist der Rest exakt $M^2N(w)/2+\kappa\langle X,w\rangle^2/2$. In der Schreibweise des ersten Papers ist $K_{\mathrm{eff}}(X)=v^2\kappa g^2/(8d)$. Seine Feldabhängigkeit bleibt erhalten.

**Quantoren.** Für jedes $v,a,\lambda>0$ mit $\sqrt{14}/4<|b|/a<8/3$, jedes $M>0$ und jedes gewählte $\kappa_+>0$ existiert $G>0$. Für **jedes** $g\ge G$ gibt es ein $0<\kappa_-<\kappa_+$ mit folgenden Eigenschaften. Innerhalb des Paars ändert sich nur $\kappa$.

1. Die vollen Potentiale haben genau dieselben inneren Symmetrien.
2. Auf der gesamten einfachen Bahn stimmen $W_-$ und $W_+$ in Wert und Ableitungen der Ordnungen eins bis drei als multilineare Abbildungen überein.
3. Für $E_+$ ist die Minimierermenge exakt die einfache Bahn mit $Y=0$.
4. Für $E_-$ besitzt eine explizit konstruierbare Konkurrenz niedrigere Energie als $(X_0,0)$.

**Beweisidee.** Die bereits verifizierte Stabilisierung gibt einen konstanten hinreichenden Wert $K$. Wo $V_0\le0$, ist $N(X)$ nach oben beschränkt. Dort dominiert $K_{\mathrm{eff}}$ bei hinreichend großem $g$ diesen Wert. Außerhalb genügt $V_0>0$. Für das zweite Potential setzt man am Cayley-Zeugen $Y=gU/M$. Dann fällt das schwere Quadrat weg und der verbleibende positive Aufschlag kann durch ein kleines positives $\kappa_-$ beliebig klein werden. Für die Ableitungen genügen $C=0$ und $\mathrm d C=0$ auf der Bahn sowie der glatte Vorfaktor von $C^2$.

Der Existenzsatz gibt keine perturbativ kleine Schranke für $G$. Der [separate Beweis mit konkreten Konstanten](Kappa4.md) behandelt $g=3$ direkt.

## 5. Versuche der Widerlegung

| Geänderte Behauptung | Ergebnis |
|---|---|
| Das Potential allein und eine Bijektion genügen. | [potential_only_fails](../MAATSO10/SymmetryChecks.lean) vertauscht zwei Punkte gleicher Energie, die nach der Verschiebung verschiedene Energien haben. Diese Bijektion verletzt die metrischen Voraussetzungen. |
| Ein positives Vorzeichen vor $15/4$ funktioniert ebenfalls. | [wrong_sign](../MAATSO10/SymmetryChecks.lean) beweist die Existenz einer reellen Gegenprobe. [P_unique und U_unique](../MAATSO10/ChannelUniqueness.lean) schließen jede andere Koeffizientenliste in diesen drei Kanälen aus. |
| Eine einzige Division durch $24$ genügt. | [wrong_norm](../MAATSO10/SymmetryChecks.lean) nutzt $P(\Phi)=588$. Die falsche Formel ergäbe $14112$. |
| Alle 420 Feldrichtungen müssten lokal übereinstimmen. | [heavy_response](../MAATSO10/HeavyJets.lean) gibt für $X$ auf der Bahn und $Y=tX$ die exakte Differenz $(\kappa_+-\kappa_-)v^4t^2/2$. |
| Schon bei $\kappa=1/2$ könnte die Referenz das globale Minimum sein. | [low_benchmark](../MAATSO10/HeavyReduction.lean) verwendet $X=-4\Phi/15$ und $Y=U(X)/2$. Die Energie ist strikt kleiner als $-63/1000$, die Referenzenergie ist null. |

## 6. Offene Arbeit und Nachweisstand

Für die Publikation ist die Trennung von statischer Reduktion und dynamischer Diagonalisierung zentral. Die vollständige Spektralrechnung, die Vertizes in der Masseneigenbasis, Quantenschleifen, die komplexe supersymmetrische Erweiterung, die Klassifikation mit Chows Satz und die Rangzahlen der Projektoren sind außerhalb dieser Lean-Aussage. Das Rechenpaket der Symmetrienotiz wurde ergänzend erneut ausgeführt. Die [Rangrechnung](../tools/check_channel_ranks.py) mit [Protokoll](../logs/channel_ranks.txt) ist separat enthalten. Sie bestätigt die Ränge mit exakter Matrixarithmetik. Die beiden Arbeitsentwürfe bleiben getrennt vom archivierten Paper.

Für $M=6,g=3$ gibt es jetzt einen [Beweis des Übergangs](KappaStar.md) mit 0,76453729957994237228 < $\kappa_{\mathrm{C}}$ ≤ $\kappa_*$ < 1,1575. Die neue Obergrenze folgt aus dem [Transfer mit der zwölften Bedingung](Twelve.md). Ob die Cayley-Gerade den globalen Wert erreicht, ist offen. Die Aussagen über die leichten Masseneigenzustände sind gesondert zu vergleichen. Aus der Symmetrie folgt keine Auswahl des physikalischen Kopplungswertes und keine Vorhersage des gemessenen Teilchenspektrums.

Die Prüfung erfolgte lokal mit OpenAI Codex. Christof Krieg gab die Forschungsfrage vor. Die neue Herleitung, Formalisierung und interne Gegenprüfung sind noch nicht unabhängig begutachtet. Die archivierte Version 1.0.1 enthält diese Erweiterung nicht.
