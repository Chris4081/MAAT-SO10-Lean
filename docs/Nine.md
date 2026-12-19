# Die neunte Bedingung im vollständigen Vierformmodell

**Nachtrag** · Die [zehnte Bedingung](Ten.md) schließt das Tupel mit $r=0.56$ aus. Die folgenden Angaben dokumentieren den früheren Stand.

**19. Dezember 2026 · Forschungsstand auf Basis von `745375f`** · [Vorheriger Stand](Seven.md) · [Lean-Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt) · [Exakte Rechenkontrolle](../logs/ninth.txt)

## Ergebnis

Die geometrischen Voraussetzungen aus Maatis Clouds `Ninth.md` lassen sich aus den Projektdefinitionen herleiten. Die [Übertragung](../MAATSO10/NinthGeometry.lean) gilt für jede reelle Vierform in zehn Dimensionen und jede global nächste einfache Einheitsvierform. Für den zuvor offenen Kandidaten gilt

$$
N=1,\quad r=9/20,\quad |z|\ge 3/4
\quad\Longrightarrow\quad P>2.104.
$$

Die Schranke ist unabhängig von $C$. Bei $|C|=2$ folgt für das unten angegebene Einfeldmodell $\widehat V_{0.03}>0.00006621$. Damit kann das alte Tupel mit $P=2$ in diesem Bereich nicht auftreten. Die [neuen globalen Sätze](../MAATSO10/ErasedResult.lean) nutzen zusätzliche Ungleichungen, die für beliebige Feldnormen gelten.

| Festes statisches Modell | Bisher hinreichend | Jetzt hinreichend | Genaue Menge der Minima in diesem Bereich |
|---|---:|---:|---|
| Ein Feld mit konstantem $K$ | $K\ge 0.04147$ | **$K\ge 0.038$** | einfache Einheitsbahn |
| Zwei Felder mit $M=6$, $g=3$ | $\kappa\ge 1.376$ | **$\kappa\ge 1.256$** | einfache Einheitsbahn mit $Y=0$ |

In beiden Zeilen gelten $v=1$, $\lambda=3$, $a=0.08355109347883612$ und $b=0.14786264428575807$. Für die [globale Schwelle](KappaStar.md) folgt

$$
0.76453729957994237228 < \kappa_{\rm C} \le \kappa_* < 1.256.
$$

Die Gleichheit der globalen und der Cayley-Schwelle sowie das Einfeldproblem bei $K=0.03$ sind offen. Die Resultate betreffen die globalen Minima des statischen Potentials. Daraus folgt keine Auswahl der Kopplungen durch die Natur und keine Aussage über Quantenschleifen.

## 1. Was bei der Projektion festgehalten wird

Für eine global nächste einfache Einheitsrichtung $e$ sei $X=re+Z$, $r=\langle X,e\rangle$, $n=N(X)$, $R=r^2$ und $q=N(Z)=n-R$. Die [Bestapproximation](../MAATSO10/SixGeometry.lean) maximiert die absolute Paarung. Die Wahl darf mehrdeutig sein. Im an $e$ angepassten Rahmen hat $Z$ nur Anteile mit null, einem oder zwei inneren Indizes. Ihre quadrierten Normen heißen $s_0,s_1,s_2$.

Die Konvention der [Projektionsrechnung](../MAATSO10/SevenProjection.lean) ist $U=\nabla C/6$. Mit $\epsilon=-1$ für $C(X)<0$ und $\epsilon=1$ sonst gilt

$$
 z=2\epsilon\langle U(Z),e\rangle,\qquad
 |C(X)|=\epsilon C(Z)+3rz,\qquad |z|\le s_2\le q.
$$

Der unorientierte Wert ist $\operatorname{tr}(Q(e)Q(Z)^2)$ in der Basis der **ungeordneten** Paare. Der Lean-Code rechnet mit geordneten Paaren, also $C=\operatorname{tr}(\mathrm{op}^3)/8$ und $s_2=\mathrm{weight2}/4$. Mit $e=e_{1234}$ und $Z=e_{1256}+e_{3456}$ erhält man unorientiert $z=s_2=2$. Die Orientierung beeinflusst die siebte Bedingung. Die neunte verwendet nur $|z|$.

Setze $W=\|X\wedge X\|^2$, $D=4n^2-\operatorname{tr}(T^2)$ und $P=2D-W$. Für $Z$ gelten entsprechende Bezeichnungen mit Index $Z$. Im Normalrahmen gelten exakt

$$
 D=D_Z+R(8s_0+6s_1+4s_2),\qquad
 W(te+Z)=4t^2s_0-kt+W_Z
$$

mit einem reellen $k$. Die Nichtnegativität bei $t=-4r$ gibt Clouds Young-Abschätzung $W\le 20R s_0+5W_Z/4$. Wegen $4W_Z\le 3D_Z$ folgt

$$
\boxed{ W\le \frac{15}{16}D+R\left(\frac{25}{2}q-\frac{65}{4}|z|\right). }
$$

Für das alte Tupel ist der zweite Summand höchstens $-0.449296875$. Die ergänzende Auswertung bei $t=-3r/4$ liefert $W\le 7R s_0+7W_Z/3\le 7R s_0+7D_Z/4$. Aus $2D-8Rq=2D_Z+8R s_0+4R s_1$ folgt somit

$$
\boxed{ W\le 7(P-8Rq). }
$$

Der Satz `ninth_normal` beweist beide Abschätzungen ohne Division durch $r$ oder $q$.

## 2. Die achsenweisen Faktoren

Jetzt wählen wir unabhängig davon einen orthonormalen Eigenrahmen von $T$ und ordnen die Eigenwerte $t_1\ge\ldots\ge t_{10}$. Der zugehörige Achsenindex in Lean beginnt bei null. Es gelten $\sum_i t_i=4n$ und $D=\sum_i f_i$ mit $f_i=t_i(n-t_i)$. Die früheren Schranken $S_3\le2n+R$ und $S_5\le3n+R$ für $S_j=\sum_{i\le j}t_i$ benutzen dasselbe globale $r$. Eine Übereinstimmung der beiden Rahmen ist nicht erforderlich.

Zerlege $X=u_i^*\wedge A_i+B_i$. In der Teilmengenbasis ist $w_i=\|\iota_i(X\wedge X)\|^2$ die Summe der Quadrate aller Achtformkomponenten mit Index $i$. Es gilt

$$
0\le w_i\le W,\qquad \sum_i w_i=8W,\qquad
w_i=4\|A_i\wedge B_i\|^2\le 6 f_i.
$$

Die entscheidende Kontrolle ist [`portion_exact`](../MAATSO10/WedgeAxis.lean). Der ältere lokale Ausdruck `localTerm` war erst nach Summation identifiziert. Für jede einzelne Achse gilt $w_i=2\,\mathrm{localTerm}_i$. Dazu wird die [Paarung der äußeren Produkte](../MAATSO10/WedgePairing.lean) gegen einen beliebigen Testvektor aus den 70 vorzeichenbehafteten Anordnungen hergeleitet. Die bereits bewiesene lokale Schranke $\mathrm{localTerm}_i\le w_i/4+3f_i/2$ liefert dann das Ergebnis. Die bloße Summenschranke $4W\le3D$ hätte diesen Schritt nicht gerechtfertigt.

Für $H_j=4n-S_j$ folgen bei $j=6,7$ durch Abziehen der ersten $j$ Beiträge und Cauchy–Schwarz

$$
 (8-j)W\le 6\sum_{i>j} f_i \le 6n H_j-\frac{6}{10-j}H_j^2 .
$$

Die [Daten im Eigenrahmen](../MAATSO10/NinthAxes.lean) enthalten die stärkere erste Ungleichung. `Ninth.six` und `Ninth.seven` verwenden bei $n=1$ die zweite.

## 3. Hodge-Dualität und ein zusätzlicher Test

Im Neunraum senkrecht zu $u_i$ hat die Achtform $B_i\wedge B_i$ einen Vektor als Hodge-Dual. Ist der Vektor null, ist die gesuchte Ungleichung trivial. Andernfalls liegt die Achtform ganz auf der dazu orthogonalen Acht-Ebene. Die Einschränkung $\beta$ von $B_i$ auf diese Ebene erfüllt

$$
\|B_i\wedge B_i\|=|\langle\beta,\star\beta\rangle|
 \le\|\beta\|^2\le\|B_i\|^2 .
$$

Damit gilt mit **Faktor 1**

$$
\boxed{W-w_i\le(n-t_i)^2,\qquad W\le 6f_i+(n-t_i)^2.}
$$

[`hodge_one`](../MAATSO10/WedgeHodge.lean) realisiert die Dualität algebraisch. Eine Neunform in zehn Dimensionen hat in der dualen Teilmengenbasis genau einen freien Index. Die Pythagoras-Identität für diese eine Zeile und Cauchy–Schwarz liefern die Schranke einschließlich des Nullfalls. Sie gilt in jedem orthonormalen Rahmen. Der Faktor ist optimal. Für $X=e_{1234}+e_{5678}$ und $i=10$ sind beide Seiten exakt 4.

Eine zweite Anwendung der Dualität verbessert die Summe. Betrachte nur die Achtformkomponenten **ohne** Achse $j$. Für jeden Index $i\ne j$ beträgt die Masse dieser Komponenten mit Index $i$ höchstens $4 f_i$. In der [Hyperflächenrechnung](../MAATSO10/Hyperplane.lean) verschwindet die zweite freie Richtung der Dualdarstellung nach Festlegung der fehlenden Achse. Damit genügt der Faktor 1 anstelle von $3/2$ im Kontraktionsschritt. Jede verbleibende Komponente wird achtmal gezählt. Im Eigenrahmen folgt

$$
8(W-w_j)\le 4(D-f_j),\qquad
\boxed{8W\le4D+44 f_j.}
$$

Für $t_{10}=0$ ergibt sich $W\le D/2$. Für kleine positive $t_{10}$ bleibt der Fehler quantitativ kontrolliert. Der globale Beweis verwendet $j=10$.


### Was sich beim Entfernen einer Achse noch gewinnen lässt

Bei der Kontrolle des zweiten neuen Tupels in Abschnitt 5 zeigte sich, dass die vorige Rechnung einen Teil der Information verliert. Entfernt man Achse $j$ bereits aus $X$, bleibt die Vierform $B_j$ mit $N(B_j)=n-t_j$ und $W(B_j)=W-w_j$. Setze $u_i=T(B_j)_{ii}$ im **ursprünglichen** Eigenrahmen und $\delta_i=t_i-u_i$. Dann ist $u_j=0$, $\delta_i\ge0$, $\delta_j=t_j$ und $\sum_{i\ne j}\delta_i=3t_j$. Es folgt

$$
\sum_i(t_i^2-u_i^2)=t_j^2+\sum_{i\ne j}(2t_i\delta_i-\delta_i^2)
  \le t_j^2+6t_1t_j-\frac{(3t_j)^2}{9}=6t_1t_j.
$$

Die Hyperflächenrechnung für $B_j$ benötigt nur Diagonaleinträge, auch wenn $T(B_j)$ in diesem Rahmen nicht diagonal ist. Damit gilt

$$
2(W-w_j)\le4(n-t_j)^2-\sum_i u_i^2
  \le D-(8n-6t_1)t_j+4t_j^2 .
$$

Mit $w_j\le6f_j$ ergibt das die [verschärfte Achsenschranke](../MAATSO10/ErasedAxis.lean)

$$
\boxed{2W\le D+(4n+6t_1-8t_j)t_j.}
$$

Die letzte Achse liefert im globalen Beweis eine Verbesserung gegenüber $2W\le D+11f_{10}$. Der Gewinn rechts beträgt $t_{10}(7n-6t_1-3t_{10})\ge0$ wegen $t_1\le n$ und $t_1+9t_{10}\le4n$.

## 4. Von lokalen Tests zu globalen Schranken

### Der Spezialfall aus der Übergabe

Unter der Annahme $P\le 2.104$ erzwingt die Restfeldschranke zunächst $W>0.92$. Die Schranken für $t_1,S_6,S_7$ begrenzen dann $\sum_i t_i^2$ durch partielle Summation gegen $t_i-t_{i+1}\ge0$. Das verbessert die Untergrenze für $W$ erneut. [`Ninth.stronger`](../MAATSO10/NinthScalar.lean) führt diese Iteration zum Widerspruch. [`ninth_bound` und `ninth_energy`](../MAATSO10/NinthGeometry.lean) setzen für eine tatsächliche Vierform alle skalaren Voraussetzungen ein. Für diesen Schritt genügt der ursprüngliche Faktor 2. Beim ungünstigeren Vorzeichen $C=-2$ wäre die Energie bereits am ausgeschlossenen Rand $P=2.104$ gleich $0.00006621210795505648$.

### Alle Normen und alle Projektionen

Für das globale Ergebnis braucht man auch die anderen $r,z,C$. Zuerst gilt

$$
 R\le0.36n\quad\Longrightarrow\quad P\ge1.81n^2.
$$

Der [Beweis](../MAATSO10/ErasedProducts.lean) zerlegt den Bereich bei $R=0.29n$. Nach Elimination von $n$ durch die Spur bleiben zehn $t_i$ und $R$ als lineare Variablen sowie $W$ vom Gewicht zwei. Das ergibt 66 quadratische Koeffizienten und den Koeffizienten von $W$. In beiden Intervallen ist $P-1.81n^2$ eine Summe von 67 Termen mit positiven rationalen Gewichten. Verwendet werden $n^2$, Produkte nichtnegativer Differenzen aus Ordnung, Bereich und Teilsummen, die Schranke für $t_1$, die letzten vier Achsen, die verschärfte Achsenschranke bei $j=10$ und $4W\le3D$. Im zweiten Intervall kommt $W\le7(P-8Rq)$ hinzu. `erased_floor` verbindet beide Identitäten mit der Geometrie, auch für $n=0$.

Die [Vergleichsrechnung](../tools/derive_ninth.py) verwendet dieselben zwei Intervalle und dieselbe Familie von Ungleichungen. Die Zahlen sind jeweils **erreichte** Werte für $P\ge p_0 n^2$. Eine Optimierung liefert die Auswahl der Terme, anschließend löst exakte rationale Arithmetik das Gleichungssystem und prüft die positiven Gewichte.

| Faktor bei $(n-t_1)^2$ | Zusätzliche Achsenschranke | $p_0$ |
|---:|:---:|---:|
| 2 | nein | 1.790 |
| 1 | nein | 1.798 |
| 2 | Hyperfläche | 1.796 |
| 1 | Hyperfläche | 1.804 |
| 1 | Achse vorher aus $X$ entfernt | **1.810** |

Die [Protokolldatei](../logs/ninth_lp.txt) enthält die rekonstruierten Werte vor dem Abrunden. Die letzten beiden Zeilen sind zusätzlich in Lean bewiesen. Die [Zwischenstufe](../MAATSO10/NinthResult.lean) ergibt bereits $K\ge0.0381$ und $\kappa_*<1.26$. Die Zahlen sind keine Optimalitätsaussage. Die dort angegebenen Grenzwerte der quadratischen Ergänzung betreffen ausschließlich diesen Teil des Beweises.

### Ausschluss nichtpositiver Energie außerhalb der Bahn

Für das Einfeldmodell ist $k=K$. Für das Zweifeldmodell gilt nach Minimierung über $Y$ die [exakte Formel](../MAATSO10/BenchmarkGlobal.lean) $k=9\kappa/[8(36+\kappa n)]$. In beiden Fällen hat die zu prüfende Energie die Form

$$
 3(n-1)^2+aP+bC+kC^2.
$$

Die quadratische Ergänzung ergibt eine Untergrenze $3(n-1)^2+aP-b^2 L$. Für $K\ge0.038$ genügt $L=1/(4\cdot0.038)$, für $\kappa\ge1.256$ genügt $L=8/1.256+2n/9$. Setzt man $P\ge1.81n^2$ ein, liegen die beiden Minima dieser unteren Parabeln über $0.00013216$ bzw. $0.00008575$.

Sei $P>0$ und die Energie dennoch nichtpositiv. Dann folgen $P<1.81n^2$ und $R>0.36n$. Wegen $8R(n-R)\le P$ muss $R\ge0.64n$ sein. Die radiale Energie verschärft das zu $R>0.5929$, also $r>0.77$. Für $n>1.175$ erzwingt die quadratische Ergänzung $P\le0.65$. Daher gilt $d^2=n-R\le0.16$, also $r\ge1$ und $d\le0.4$. Aus $|C|\le(3r+5.59d)d^2$ folgt $|C|\le0.7P$. Der radiale Term überkompensiert jetzt jeden möglichen Verlust in $aP+bC$. Es bleibt $n\le1.175$, daher $k\ge0.0377$.

Der [letzte Schritt](../MAATSO10/NinthCost.lean) behandelt $|C|\le3rd^2$ direkt, mit $d^2=q$. Andernfalls gilt $d>0$. Für $u=(|C|-3rd^2)/d^2$ liefern die Kubikschranke und die fünfte Bedingung

$$
 u^2\le31.25d^2,\qquad P\ge(8r^2+7u^2/85)d^2 .
$$

Quadratische Ergänzungen ergeben einen Widerspruch. Die Teilungspunkte für $u$ sind $0.92,1.4,1.6$, für große $u$ kommen die Radien $0.8,0.83,0.85,0.87,0.885,0.90$ hinzu. Der Fall $P=0$ wird separat durch die bereits bewiesene Charakterisierung und den radialen Term erledigt. Die [abschließenden Sätze](../MAATSO10/ErasedResult.lean) heißen `MAAT.Benchmark.Deletion.constant`, `two_field` und `interval`. Die strikte obere Schranke für $\kappa_*$ benutzt das [Auftreten eines weiteren Minimierers an der Schwelle](../MAATSO10/ThresholdLaw.lean).

## 5. Versuch der Widerlegung bei K = 0.03

Der [erste neue Kandidat](../MAATSO10/NinthChecks.lean) mit $n=1$, $r=z=0.5$, $P=2$, $C=-2$ passiert die skalaren Tests. Sein vorgegebenes Spektrum hat $t_1=\dots=t_4=0.75$. **Diese Realisierung ist ausgeschlossen.** Der [Satz `saturation`](../MAATSO10/NinthLimit.lean) ergibt für jede Vierform

$$
 4R\le n,\qquad S_4\ge3n\quad\Longrightarrow\quad C=0.
$$

Dazu kann man sogar einen beliebigen orthonormalen Rahmen wählen und für $S_4$ die Summe der ersten vier Diagonaleinträge nehmen. Nennt man den rein inneren Koeffizienten $x_4$, so gilt durch Zählen und die vier Dreifachkontraktionen $S_4+2x_4^2\le2n+4R\le3n$. Also ist $x_4=0$ und $S_4=3n$. Jeder nichtverschwindende Summand der Vierform hat genau drei innere Indizes. Ein Produkt aus drei solchen Koeffizienten hätte neun innere Indexvorkommen. In der Spur des Kubus kommt jeder Index paarweise vor. Das ist unmöglich. Die Widerlegung benötigt hier die angegebene Vierachsensumme.

Für den **zweiten Kandidaten** bestätigen [`trial_003` und `trial_axis`](../MAATSO10/NinthLimit.lean) die folgenden Daten exakt.

$$
 n=1,\quad r=0.56,\quad q=0.6864,\quad z=0.4,\quad
 C=-2,\quad P=2,\quad D=1.5904,\quad W=1.1808.
$$

| Achsen | 1–4 | 5–6 | 7 | 8–9 | 10 |
|---|---:|---:|---:|---:|---:|
| $t_i$ je Achse | 0.74 | 0.26 | 0.24 | 0.10 | 0.08 |
| $w_i$ je Achse | 1.15 | 1.15 | 1.08 | 0.52 | 0.4264 |

Es gelten die neun skalaren Bedingungen, die gemeinsame Schranke aus [`ProjectionFloor`](../MAATSO10/ProjectionFloor.lean), die zehn Achsentests mit Faktor 1 und sogar $8(W-w_i)\le4(D-f_i)$ für jede Achse. Hier sind $4R=1.2544$ und $S_4=2.96$. Der Randfall greift nicht. Doch [`trial_impossible`](../MAATSO10/ErasedAxis.lean) schließt **jedes** Profil mit diesem Spektrum bei $N=1$ und $P=2$ aus. Selbst mit dem maximal zulässigen $w_{10}=6f_{10}=0.4416$ wäre $2(W-w_{10})\ge1.4784$. Die verschärfte Rechnung verlangt höchstens $1.3312$.

Der **dritte Kandidat** behält $n=1$, $r=0.56$, $q=0.6864$, $z=0.4$, $C=-2$ und $P=2$. Er ändert das Spektrum und die davon abhängigen Größen. [`next_axis` und `next_003`](../MAATSO10/NinthNext.lean) prüfen jetzt auch die verschärfte Achsenschranke für sämtliche zehn Indizes.

| Achsen | 1–4 | 5–10 |
|---|---:|---:|
| $t_i$ je Achse | $3/4$ | $1/6$ |
| $w_i$ je Achse | $10/9$ | $22/27$ |

Damit sind $D=19/12$, $W=7/6$, $S_4=3$ und $4R=1.2544>1$. Die Energie bei $K=0.03$ beträgt exakt $-0.0086231016138439$.

Dieses Beispiel widerlegt die **Hinlänglichkeit dieser skalaren Tests** für den gewünschten Positivitätsbeweis. Ob eine Vierform diese Daten besitzt, bleibt offen. Die Energie des Tupels verschwindet bei $K_0=(b-a)/2$ und im reduzierten Modell bei $\kappa_0=288K_0/(9-8K_0)$, näherungsweise $0.03215578$ und $1.05926159$. Das sind Grenzen der verwendeten Abschätzungen. Als untere Schranken der physikalischen Modelle wären sie unbegründet.

## 6. Prüfung und Herkunft

Maatis Cloud lieferte `Ninth.md` und die beiden skalaren Lean-Dateien. Die Originaldateien wurden separat ausgeführt. [`NinthScalar.lean`](../MAATSO10/NinthScalar.lean) führt die zwölf Sätze mit gemeinsamen Importen zusammen. Die Axiomenabfragen stehen im [zentralen Audit](../tools/Audit.lean). Die weiteren geometrischen Beweise, der globale Transfer und die Gegenproben entstanden mit OpenAI Codex im Forschungsprojekt von Christof Krieg.

| Eingabe | SHA-256 |
|---|---|
| MAAT_Ninth.zip | `eaf7cc1933d007620f1f58d3cbf549a1d02ffa11836b6420d656e0d279e8594f` |
| Ninth.md | `943ae9d2475d6dddc3a61946ed75a175ce2ae7304d6b15082db23ac303a2f7da` |
| NinthPlus.lean | `4fc0d2e7e89005ff6cbb83f1f0db5ba26542c0961ee081963416336c8d9680d1` |
| Tail.lean | `8914a0a995c4592db969eaa16d2180f01a986b718b09d69755accea2afdfb209` |

Die [zwei stufenweisen lokalen Builds](../logs/primary.txt) mit Lean 4.24.0 nutzten getrennte Ausgabeverzeichnisse und dieselbe Werkzeugkette. Sie umfassen 168 Fachmodule und jeweils 535 Axiomenabfragen. Auf den Stand mit 506 Abfragen folgten 17 und 12 weitere für die zusätzlichen Modulgruppen. Vor jeder Ergänzung wurden die unveränderten Quellen und die bisherige Abfrageliste verglichen. Zulässig sind `propext`, `Classical.choice` und `Quot.sound`. Die [Satztypen](../logs/statements.txt) zeigen die jeweiligen Hypothesen.

Eine getrennte [Kontrollrechnung](../tools/check_ninth.py) prüft die vier Identitäten koeffizientenweise mit Brüchen, die skalaren Tupel und die Normierungen an vier Kontrollfällen, 64 allgemeinen ganzzahligen Vierformen sowie 64 Paaren in Normalform. Der Startwert ist 9019. Die Einschränkung auf normale Komponenten garantiert allein keine global nächste Richtung. Diese Tests ergänzen den allgemeinen Beweis. Externe Reproduktion und fachliche Begutachtung stehen aus.

```sh
python3 tools/check_ninth.py
python3 tools/check_audit.py
# Optionaler Vergleich mit NumPy, SciPy und SymPy
python3 tools/derive_ninth.py
```

[Anleitung für einen neuen Build](../README.de.md) · [Übergabe des neuen Tupels](Cloud_Nine.md)
