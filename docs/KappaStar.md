# Die globale Schwelle und der Cayley-Kandidat

**19. Dezember 2026 · Lokaler Forschungsstand · Unveröffentlicht**

[Schwellensatz in Lean](../MAATSO10/ThresholdLaw.lean) · [Cayley-Gerade](../MAATSO10/CayleyLine.lean) · [Neue Obergrenze](Twelve.md) · [Offene Bedingung](../MAATSO10/CayleySphere.lean) · [Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt)

## Ergebnis

Für die im [vorigen Bericht](Kappa4.md) fixierten Werte $v=1,\ \lambda=3,\ M=6,\ g=3,\ a=0.08355109347883612,\ b=0.14786264428575807$ ist in Lean bewiesen

$$
 \boxed{0.76453729957994237228 < \kappa_{\mathrm{C}}
 \le \kappa_* < 1.1575 .}
$$

Die exakte Schwelle auf der ganzen vorzeichenbehafteten Geraden $X=-t\Phi$ heißt hier $\kappa_{\mathrm{C}}$. Sie ist kleiner als $0.76453729957994237229$. Das globale Maximum über alle 210 reellen Koordinaten heißt $\kappa_*$. **Die Gleichheit $\kappa_*=\kappa_{\mathrm{C}}$ ist offen.** Selbst eine bewiesene Gleichheit würde weitere gleich starke Richtungen zulassen.

| Bereich für $\kappa\ge0$ | Aussage über das ursprüngliche Zweifeldpotential $E_\kappa$ |
|---|---|
| $\kappa<\kappa_*$ | Eine Konfiguration hat weniger Energie als die Referenz. |
| $\kappa=\kappa_*$ | Die Referenz und mindestens eine Konfiguration außerhalb der einfachen Bahn minimieren gemeinsam. |
| $\kappa>\kappa_*$ | Die gesamte Minimierermenge ist die einfache Einheitsbahn mit $Y=0$. |

Insbesondere genügt $\kappa=2.163$ sicher für die letzte Zeile. Am Cayley-Wert gibt es sicher einen Gleichstand bei Energie null. Ob die Energie dort irgendwo negativ wird, ist genau die offene Frage. Der Wert von $\kappa$ ist ein Parameter dieses klassischen Modells. Die Rechnung liefert keine experimentelle Auswahl von $\kappa$.

## 1. Weshalb das Maximum existiert

Nach der exakten Minimierung in $Y$ gilt mit $n=N(X)$, $p=P(X)$, $c=C(X)$

$$
 V_0=3(n-1)^2+ap+bc,\qquad
 W_\kappa=V_0+\frac{9\kappa}{8(36+\kappa n)}c^2.
$$

Der Rest des vollen Potentials ist nichtnegativ und verschwindet genau bei $Y=Y_*(X)$ aus [HeavyReduction](../MAATSO10/HeavyReduction.lean). Der Faktor $8(36+\kappa n)$ ist positiv. Daher

$$
 8(36+\kappa n)W_\kappa=288V_0+\kappa(9c^2+8nV_0).
$$

Auf $Z=\overline{\{X:V_0(X)<0\}}$ liegt keine einfache Einheitsform, denn jede hat eine offene Umgebung mit $V_0\ge0$. Die Menge ist beschränkt, abgeschlossen und durch einen rationalen Cayley-Zeugen nicht leer. Auf $Z$ ist $V_0\le0$. Der frühere strenge Positivitätsbeweis bei $\kappa=3.56$ außerhalb der einfachen Bahn erzwingt $9c^2+8nV_0>0$ auf ganz $Z$. Damit ist

$$
 \kappa_*=\max_{X\in Z}\frac{-288V_0(X)}{9C(X)^2+8N(X)V_0(X)}
$$

ein angenommenes Maximum einer stetigen Funktion. Die einfache Bahn mit ihrem möglichen Quotienten $0/0$ geht in die Maximierung nicht ein. Die Randpunkte von $Z$ mit $V_0=0$ liefern null. Außerhalb von $Z$ entstehen bei positivem $\kappa$ keine zusätzlichen Nullstellen außerhalb der Referenzbahn.

Lean beweist die Existenz und das Vorzeichenkriterium in [Threshold](../MAATSO10/Threshold.lean). Die Äquivalenzen `reference_threshold`, `exact_threshold` und der zusätzliche Minimierer `star_transition` stehen in [ThresholdLaw](../MAATSO10/ThresholdLaw.lean). Die strenge und die nichtstrenge Schwelle unterscheiden sich genau am Randpunkt.

## 2. Die exakte Cayley-Schwelle

Für $X=-t\Phi$ sind $n=14t^2,\ p=588t^4,\ c=-168t^3$. Definiere

$$
 v(t)=588(1+a)t^4-168b t^3-84t^2+3,\qquad
 d(t)=254016t^6+112t^2v(t).
$$

Die Zahl $u$ ist die eindeutige Nullstelle von $(v'd-vd')/t$ im rationalen Intervall

$$
 [0.25808139045131233211842875,\ 0.25808139045131233211842876].
$$

Die Division durch $t$ wird im Polynom vor der Auswertung gekürzt. In [CayleyRoot](../MAATSO10/CayleyRoot.lean) liefern exakte Vorzeichen und der Zwischenwertsatz eine Nullstelle und die Schranken für $\kappa_{\mathrm{C}}=-288v(u)/d(u)$. Numerisch ist $N(-u\Phi)\simeq0.9324840573619582$. Die Rechnung berücksichtigt also eine Änderung des Radius.

Für $G(t)=288v(t)+\kappa_{\mathrm{C}}d(t)$ verschwinden Wert und erste Ableitung bei $u$. In [CayleyLine](../MAATSO10/CayleyLine.lean) liefert `certificate` nach Einsetzen dieser Bedingungen die Faktorisierung $G(t)=(t-u)^2 R(t)$. Alle Koeffizienten von $R$ sind positiv. Für $t<0$ ist $G(t)>G(-t)$. Damit ist $u$ der einzige Nullpunkt auf der Geraden. `root_unique`, `line_threshold` und `line_max` schließen die globale Radialrechnung ohne lokale Optimierungsannahme ab.

[`global_cayley_iff`](../MAATSO10/CayleySphere.lean) formuliert den Test direkt für die Konfiguration $(-u\Phi,Y_*(-u\Phi))$ im vollen Modell. [`refutation_iff`](../MAATSO10/CayleyLine.lean) macht die Falsifikation konkret. Ein einziges $X$ mit $W_{\kappa_{\mathrm{C}}}(X)<0$ widerlegt die Vermutung.

## 3. Wie weit die bisherigen Abschätzungen reichen

Der [Transfer mit der zwölften Bedingung](Twelve.md) liefert die oben genannte Schranke. Die nachfolgende ältere Schranke $\kappa_{\mathrm{R}}$ zeigt die Grenze der gröberen Bedingungen. Die [vollständige Prüfung des Cloud-Transfers](Transfer.md) liefert $\kappa_*<\kappa_{\mathrm{S}}=2.162442185333483327889\ldots$. Der [strikte Rand](../MAATSO10/SharpStrict.lean) nutzt einen zusätzlichen Restterm bei der Projektion.

Für jede Vierform existieren $r,d\ge0$ mit $n=r^2+d^2$ und

$$
 p\ge nd^2,\quad p\ge8r^2d^2,\quad |c|\le(3r+6d)d^2 .
$$

Betrachtet man diese Bedingungen isoliert, ist die genaue Schwelle für Nichtnegativität im skalaren Problem

$$
 n_0=\frac{6+2b^2/9}{6+7a/4},\qquad
 \kappa_{\mathrm{R}}=\frac{8b^2}{3-(3+7a/8)n_0^2}
 \simeq2.62531626615951877 .
$$

[ThresholdUpper](../MAATSO10/ThresholdUpper.lean) ergänzt das Quadrat in $c$. Für $p\ge7n^2/8$ bleibt mindestens $(3+7a/8)(n-n_0)^2$. Ein negativer Wert im Rest würde $r^2>0.82$ und $n<1.3$ erzwingen. Mit $q=|c|/p$ folgen $q\le0.415+0.915d$, $p\ge6.56d^2$ und $K_{\mathrm{eff}}\ge0.073$. Das positive Polynom aus `small` schließt diese Möglichkeit aus. Bei $p=0$ gilt für Vierformen bereits $c=0$.

`scalar_obstruction` setzt $n=n_0$, $r^2=n_0/8$, $d^2=7n_0/8$, $p=7n_0^2/8$ und $c=-2b(8/\kappa_{\mathrm{R}}+2n_0/9)$. Dieses Zahlentupel erfüllt die drei Bedingungen, hat bei $\kappa_{\mathrm{R}}$ Energie null und darunter negative Energie. **Es ist kein nachgewiesenes Feld.** Es erklärt, weshalb jede Verbesserung mit diesem Ansatz zusätzliche Information über echte Vierformen braucht.

## 4. Das verbleibende geometrische Problem

Auf der Sphäre $N(Y)=14$ genügen zwei parameterfreie Ungleichungen

$$
 \boxed{|C(Y)|\le168,\qquad
 P(Y)\ge7|C(Y)|-\frac{C(Y)^2}{48}.}
$$

Der [Spinorbeweis für die erste Schranke](CubicMoment.md) ist zur Begutachtung ausgearbeitet. Der skalare Teil ist formal geprüft. Die Spektraldaten sind bislang außerhalb von Lean hergeleitet. **Die zweite Schranke ist für allgemeine Vierformen offen.** Ein Gegenbeispiel zur zweiten Schranke allein würde nur diesen hinreichenden Weg ausschließen.

Zur Herleitung schreibe $X=tY$ mit $t\ge0$ und $s=|C(Y)|/168\in[0,1]$. Dann ist $P(X)\ge588t^4s(2-s)$. Setze $K=9\kappa_{\mathrm{C}}/(8(36+14\kappa_{\mathrm{C}} t^2))$. Die untere Schranke für $W$ ist

$$
 3(14t^2-1)^2+(1176at^4-168bt^3)s+
 (168^2 Kt^6-588at^4)s^2.
$$

Bei nichtpositivem quadratischem Koeffizienten genügen die Randwerte $s=0,1$. Sie sind das radiale Quadrat und das bereits geprüfte Cayley-Potential. Bei positivem Koeffizienten muss $t>0.26$ gelten, dann ist der lineare Term positiv. Der Nullvektor ist gesondert behandelt. Siehe [CayleyAngular](../MAATSO10/CayleyAngular.lean), [CayleySphere](../MAATSO10/CayleySphere.lean) und [CubicMoment](../MAATSO10/CubicMoment.lean).

`search_region` beweist für jeden echten Widerleger $0.71<N(X)<1.29$ und $C(X)<0$. `sphere_obstruction` erzwingt dann auf der normierten Sphäre eine Verletzung mindestens einer der beiden eingerahmten Schranken.

### Eine Familie außerhalb der Cayley-Geraden

Setze $e=e_{1234}$, $f=e_{5678}$ und

$$
 X=(s+d)e+(s-d)f+z(\Phi-e-f).
$$

[Exakte symbolische Expansion](../tools/cayley_exact.py) ergibt für beliebige reelle $s,d,z$

$$
 N=2(s^2+d^2+6z^2),\quad C=24z^2(3s+4z),\quad
 P=3N^2-48d^2(s^2-2z^2).
$$

[`family_safe`](../MAATSO10/CayleyFamily.lean) beweist $W_{\kappa_{\mathrm{C}}}\ge0$ für alle Felder mit diesen Invarianten. Die Zuordnung der drei Koordinatenformeln zum Feld wurde separat in SymPy geprüft. Auf $N=14$ genügt nach Betragsbildung $s,z\ge0$. Schreibe $T=7-z^2(3s+4z)$ und $L=7-8z^2$. Es gilt $T=\tfrac32 z((s-z)^2+d^2)+\tfrac72(z-1)^2(z+2)\ge0$. Der kritische Rest ist

$$
\begin{aligned}
 T^2-4d^2(s^2-2z^2)
 ={}&(2s^2+4z^2-7-Lz^2/2)^2+z^4(8-3s-4z)^2\\
 &+2Lz^2\left((s-3/2)^2+(z^2-11/16)^2+
 \tfrac52(z-4/5)^2+\tfrac{227}{1280}\right).
\end{aligned}
$$

Für $L\ge0$ ist die rechte Seite nichtnegativ. Für $L<0$ ist $s^2-2z^2=L-d^2<0$, also genügt die linke Seite. Die Familie enthält einfache Formen und die Cayley-Gerade. Es gibt keinen Beleg dafür, dass sich jede relevante Vierform durch eine Rotation in diese Familie überführen lässt.

## 5. Lokale Prüfung im gesamten 210-dimensionalen Raum

In der orthonormalen Basis aufsteigender Vierergruppen bezeichne $B_i$ den Beitrag einer Basiskoordinate zur Paarmatrix $Q=Q(\Phi)$. Die [exakte Matrixrechnung](../tools/cayley_exact.py) prüft $\nabla P(\Phi)=168\Phi$, $\nabla C(\Phi)=36\Phi$ und die Hesse-Matrizen

$$
\begin{aligned}
 (H_C)_{ij}&=3\mathrm{tr}\thinspace B_i(B_j Q+Q B_j),\\
 (H_P)_{ij}&=336\delta_{ij}+48\Phi_i\Phi_j
 -4\mathrm{tr}\thinspace B_i(B_j Q^2+Q B_j Q+Q^2 B_j).
\end{aligned}
$$

Die Formeln folgen durch Ableitung von $C=\mathrm{tr}\thinspace Q^3$, $P=6N^2-\mathrm{tr}\thinspace Q^4$. Die Matrizen sind symmetrisch und kommutieren. Das [Protokoll](../logs/cayley_exact.txt) berechnet die Dimensionen als Nullitäten der vertikal kombinierten Matrizen $H_P-pI,H_C-cI$. Die Summe ist 210.

| $p$ | $c$ | Dimension | Typ |
|---:|---:|---:|---|
| 168 | −12 | 27 | quer |
| 168 | 36 | 23 | Rotation |
| 216 | 0 | 35 | quer |
| 264 | 18 | 7 | quer |
| 280 | −6 | 96 | quer |
| 328 | −6 | 21 | quer |
| 504 | 72 | 1 | radial |

Bei $X=-u\Phi$ ist der Gradient parallel zu $\Phi$ und wegen der Radialgleichung null. Schreibe $W=F(N,C)+aP$. Aus der Stationarität folgt $2F_N=36u F_C-168au^2$. Auf $\Phi^\perp$ verschwinden die äußeren Produkte der Gradienten von $N,C$. Daher ist der Eigenwert des reduzierten Hessians

$$
 au^2(p-168)+u\left[b-2K_{\mathrm{eff}}(14u^2)\,168u^3\right]\,(36-c).
$$

[`transverse`](../MAATSO10/CayleySphere.lean) prüft die strikte Positivität für die fünf Querblöcke. Der radiale Eigenwert ist positiv durch den positiven Restfaktor der doppelten Nullstelle. Die 45 infinitesimalen Rotationen spannen nach der exakten Rangrechnung den gesamten 23-dimensionalen Nullraum auf. Die übrigen 187 Richtungen bilden den positiven Normalraum.

Damit ist die Cayley-Bahn lokal minimal. Für eine nahe Konfiguration wähle einen nächstgelegenen Punkt der kompakten Bahn. Die Differenz steht senkrecht auf der Bahntangente. Eine Drehung bringt den nächsten Punkt zurück nach $-u\Phi$, wo das Taylor-Argument auf dem Normalraum strikte Positivität für kleine, von null verschiedene Abstände liefert. Die quadratische Ergänzung überträgt das Resultat auf das volle statische Potential. Diese lokale Beweiskette kombiniert Handrechnung, exakte Matrixprüfung und Lean-Teilsätze. Eine vollständige Lean-Formalisierung der Matrixzuordnung und des lokalen Arguments steht aus.

## 6. Numerische Widerlegungsversuche

Die Suche ist explorativ. Ein Vorlauf mit 300 Starts und Profile bei festgehaltenem $C$ motivierten weitere Tests. Bei der Hauptsuche waren alle 210 Koordinaten einschließlich des Radius frei. Die neun Gruppen enthielten dichte, dünn besetzte und räumlich eingeschränkte Startwerte, Nachbarschaften einfacher, Cayley- und Kähler-Formen sowie Vorzeichenwechsel und Mischungen. Die Startbereiche beschränkten die Optimierung nicht.

- [1 440 Minimierungen von W](../logs/cayley_search.txt) bei gerundetem $\kappa_{\mathrm{C}}$, kein Wert unter $-10^{-9}$. Kleinster Wert etwa $-3.94\cdot10^{-16}$. Der größte Fehler von 32 Richtungsableitungsvergleichen lag bei $1.54\cdot10^{-10}$. Zwei Läufe mit Warnstatus und 33 weitere Endpunkte mit anderen Invarianten wurden nachträglich je dreimal mit BFGS geprüft. Bei den 105 Nachprüfungen trat eine Warnung auf. Die 99 übrigen andersartigen Endpunkte lagen bei etwa $+0.04622$.
- [Je 1 440 weitere Minimierungen](../logs/angle_search.txt) für die kubische und quartische Bedingung. Kein Wert unterschritt $-10^{-9}$. Der Optimierer meldete 54 bzw. 166 Warnungen. Nach Normierung lag die Norm des tangentialen Gradienten in allen diesen Suchen unter $10^{-6}$. Die Rechnung lief auf der Einheitssphäre mit $s=-C/\sqrt{72/7}$, beide Vorzeichen sind durch $X\mapsto-X$ zugänglich.
- Die Klassifizierung nach $N,P,C$ identifiziert keine Bahn. Eine endliche Suche kann isolierte oder schwer erreichbare Minima verfehlen. Die Zahlen sind keine Wahrscheinlichkeiten für die Vermutung.

## 7. Reproduktion und nächster Test

Die Hauptprüfung läuft mit `sh tools/check.sh` gemäß [Projektanleitung](../README.de.md). Die vier zusätzlichen Rechnungen verwendeten Python 3.11.8, NumPy 2.4.6, SciPy 1.17.1 und SymPy 1.14.0. Die symbolischen Skripte und die Optimierung teilen die Koordinatentabelle. Die Optimierung liefert keine Lean-Prämisse.

```sh
python3 -B tools/cayley_exact.py
python3 -B tools/spin_check.py
python3 -B tools/search_cayley.py
python3 -B tools/search_angles.py
```

Der nächste Beweisversuch sollte die Differenz $48P+C^2-336|C|$ auf $N=14$ kontrollieren. Für einen numerischen Verletzer wäre erst die Minimierung von $W_{\kappa_{\mathrm{C}}}$ über seinen Radius entscheidend. Ein Feld mit rationalen Koordinaten und $W_{0.76453729957994237229}(X)<0$ würde dank Monotonie und der exakten oberen Cayley-Klammer bereits zur Widerlegung genügen.

Fragestellung von Christof Krieg. Herleitungen, Implementierung, Prüfungen und diese Arbeitsnotiz wurden mit OpenAI Codex erstellt. Externe Reproduktion, Neuheitsprüfung und Begutachtung stehen aus. Das ursprüngliche Paper und die archivierte Version 1.0.1 bleiben unverändert.
