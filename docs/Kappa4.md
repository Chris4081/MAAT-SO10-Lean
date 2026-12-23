# Globale Stabilität bei M = 6, g = 3 und κ = 4

**Prüfbericht vom 19. Dezember 2026** · Zwei reelle SO(10)-Vierformen · Klassisches statisches Potential

[Hauptsatz und Modellvergleich](../MAATSO10/BenchmarkGlobal.lean) · [Gegenproben](../MAATSO10/BenchmarkChecks.lean) · [Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt) · [Rechenkontrolle](../logs/benchmark.txt)

Der [Folgebericht zur Schwelle](KappaStar.md) verschärft beide Schranken und trennt den globalen Übergang vom Cayley-Wert.

## Ergebnis und Bedeutung

Für die im Folgeentwurf angegebenen exakten Dezimalwerte beweist Lean

$$
\mathcal V_4(X,Y)\ge 0,\qquad
\mathcal V_4(X,Y)=0\ \Longleftrightarrow\
X\in \mathrm{SO}(10)\cdot e_{1234}\ \text{und}\ Y=0.
$$

Die Referenz ist bei $\kappa=1/2$ ein lokales Minimum. Eine andere Konfiguration hat tiefere Energie. Bei $\kappa=4$ ist die ganze Referenzbahn die vollständige Menge der globalen Minima. Beide Potentiale haben dieselben inneren Symmetrien. Nach statischer Minimierung in $Y$ stimmen entlang der Bahn die Werte und alle Fréchet-Ableitungen bis Ordnung drei überein. Das ist jetzt für **dieselben beiden Zahlenbeispiele** bewiesen.

| Kopplung bei festem $M=6,\ g=3$ | Formaler Befund |
|---|---|
| $0\le\kappa\le 0{,}764532$ | Ein rationaler Cayley-Zeuge hat tiefere Energie als die Referenz. |
| $0{,}764532<\kappa<3{,}56$ | Die neuen Schranken entscheiden diesen Bereich nicht vollständig. |
| $\kappa\ge3{,}56$ | Genau die Referenzbahn bei $Y=0$ minimiert global. |

Die beiden äußeren Bereiche sind hinreichende Tests. Der exakte Übergang ist offen. Die Grenzen gelten für die festgelegten Parameter und die hier gewählte Normierung.

## 1. Abgleich der Konventionen

Die Ursprungsarbeit verwendet $N(X)=\|X\|^2$, $P=6N^2-\mathrm{tr}\thinspace Q^4$ und $C=\mathrm{tr}\thinspace Q^3$. Die Symmetrienotiz und das Zweifeldmodell verwenden dieselben Größen und $U=\nabla C/6$. Die zwei Felder besitzen je 210 reelle Komponenten. Für die Rechnung gelten durchgehend

$$
v=1,\quad \lambda=3,\quad
a=0.08355109347883612,\quad b=0.14786264428575807.
$$

Die Konstanten werden in Lean als exakte reelle Zahlen verarbeitet. Die Definitionen stehen in [BenchmarkScalar](../MAATSO10/BenchmarkScalar.lean), [SymmetryBase](../MAATSO10/SymmetryBase.lean) und [HeavyReduction](../MAATSO10/HeavyReduction.lean). Es gilt

$$
V_0=3(N-1)^2+aP+bC,\qquad
\mathcal V_\kappa=V_0+\tfrac12\|6Y-3U\|^2+
\tfrac\kappa2\langle X,Y\rangle^2 .
$$

Die exakte quadratische Ergänzung in $Y$ liefert mit $Y_*$ aus Heavy.best und $w=Y-Y_*$

$$
\mathcal V_\kappa=W_\kappa(X)+18\|w\|^2+
\tfrac\kappa2\langle X,w\rangle^2,\qquad
W_\kappa=V_0+\frac{9\kappa}{8(36+\kappa N)} C^2 .
$$

Der Rest ist für $\kappa\ge0$ nichtnegativ und verschwindet genau bei $w=0$. Auf der einfachen Bahn gilt $U=0$, also $Y_*=0$. Die eindimensionale Funktion $K_\kappa(N)$ ist der Koeffizient vor $C^2$. Eine Klein-Feld-Näherung wird an keiner Stelle benötigt.

## 2. Der von Christof eingebrachte Zweibereichsbeweis

Für $\kappa=4$ lautet der Koeffizient $K_4(N)=9/(72+8N)$. Der Vorschlag setzt die frühere hinreichende Konstante $1/10$ voraus. Abschnitt 3 schließt diese Voraussetzung in Lean.

**Bis $N=2$.** Es gilt $K_4(N)\ge9/88>1/10$. Damit folgt aus der strikten Positivität von $V_0+C^2/10$ abseits der Bahn auch die von $W_4$. Auf der Bahn sind $P=C=0$ und $N=1$.

**Ab $N=2$.** Das Quadrat in $C$ ergibt mit $aP\ge0$ und $|b|\le0.148$

$$
W_4\ge 3(N-1)^2-\frac{0.148^2(72+8N)}{36}.
$$

Am linken Rand beträgt die rechte Seite $828691/281250=2.946456888\ldots$. Der formale Beweis verwendet $(N-2)^2\ge0$ und $N\ge2$ und liefert auf dem ganzen Bereich die strikte Schranke $W_4>2.94645$. Die Bereiche überlappen am Rand.

**Gegenprobe.** Der Vergleich mit konstantem $1/10$ gilt nur bis $N=9/4$. Bei $X=\Phi/2$ mit der Cayley-Form $\Phi$ sind $N=7/2$, $C=21$ und $K_4=9/100$. Daher ist $W_4-(V_0+C^2/10)=-441/100$. Das widerlegt eine globale Übertragung der inneren Abschätzung. Die äußere Abschätzung sichert dort trotzdem positive Energie.

## 3. Warum die Konstante 1/10 tatsächlich genügt

Die frühere Diskussionsnotiz diente als Ausgangspunkt. Die neue Herleitung nutzt nur die schon im ersten Lean-Projekt bewiesenen Schranken $D\le P\le2D$, $D\ge0$. Es genügt eine gröbere Spurabschätzung als im Entwurf. Die Tangente aus dem früheren Beweis entfällt.

### Geometrischer Teil

Wähle einen nächsten Punkt der kompakten Einheitsbahn und drehe ihn auf $e=e_{1234}$. Setze $X=re+Z$, $r\ge0$, $d^2=N(Z)$, $n=N(X)$, $p=P(X)$, $c=C(X)$. Die radiale Projektion und die Tangentialbedingungen entfernen Komponenten von $Z$ mit vier und drei internen Indizes. [ConeDistance](../MAATSO10/ConeDistance.lean) und [BenchmarkTenth](../MAATSO10/BenchmarkTenth.lean) liefern

$$
n=r^2+d^2,\qquad n(n-r^2)\le p,\qquad
8r^2d^2\le p,\qquad |c|\le(3r+6d)d^2.
$$

Die erste Ungleichung verwendet die nach Größe geordneten Eigenwerte von $T(X)$. Ihre Summe ist $4n$. Der Defekt $D$ ist mindestens $n$ mal der Summe ab dem fünften Eigenwert. Diese Summe deckt jeden Anteil außerhalb des ersten Viererblocks ab. Das Maximum der absoluten Projektion kann den Fehler nur verkleinern. Die Kontrolle des Vorzeichens verwendet einen Achsenwechsel und die Invarianz der Bahn.

Für die zweite Ungleichung setzt [ConeTensor](../MAATSO10/ConeTensor.lean) $I=\sum_{i=1}^4 T_{ii}(Z)$ und zeigt

$$
D(\pm re+Z)=D(Z)+r^2(8d^2-2I).
$$

Die zwei Vorzeichen heben in der Summe der beiden $P$-Werte den ungeraden Term auf. Mit der internen Paargewichtung $w_2$ des ersten Projekts ist diese Summe $2P(Z)+2r^2(12d^2-w_2)$. Aus [ConeWeights](../MAATSO10/ConeWeights.lean) folgt $w_2\le2I$. Subtraktion von $P(-re+Z)\le2D(-re+Z)$ und $P(Z)\ge D(Z)$ ergeben $P(re+Z)\ge8r^2d^2$.

Für die dritte Ungleichung genügt Cauchy–Schwarz in der Paardarstellung. Es gilt $C(Z)^2\le6N(Z)\mathrm{tr}\thinspace Q(Z)^4\le36N(Z)^3$. Der schon formal geprüfte gemischte Beitrag ist höchstens $3rd^2$ im Betrag.

### Rationale Rechnung

Für $p=0$ gilt $D=C=0$. Dann entscheidet der radiale Term. Bei $n=1$ ergibt der Null-Defekt-Satz genau die einfache Bahn. Auch der Ursprung ist abgedeckt.

Für $p>0$ nehme man $V_0+c^2/10\le0$ an. Mit $A=0.0835<a$ und $B=0.148>|b|$ folgt durch quadratische Ergänzung

$$
3(n-1)^2+Ap\le 0.05476.
$$

Schreibe $R=r^2$. Falls $R\le1/4$, widerspricht bereits das Minimum von $3(n-1)^2+An(n-1/4)$ der letzten Schranke. Für $1/4\le R\le0.83$ liefert $p\ge8R(n-R)$ nach Minimierung in $n$ die Untergrenze

$$
8AR(1-R)-(8AR)^2/12 .
$$

Sie ist konkav in $R$ und an beiden Enden größer als $0.05476$. Damit gilt $R>0.83$, $r>0.91$ und $p\ge6.64d^2$. Die kubische Abschätzung und die angenommene Nichtpositivität geben gleichzeitig

$$
0.56p\le |c|\le(0.413+0.91d)p.
$$

Mit diesen beiden Richtungen folgt der Widerspruch aus

$$
0<A-B(0.413+0.91d)+0.1(0.56)^2\,6.64d^2 .
$$

Das Minimum dieses Polynoms beträgt exakt $795203/1328000000$. Der Beweis in [BenchmarkScalar](../MAATSO10/BenchmarkScalar.lean) benutzt ausschließlich algebraische Ungleichungen. [BenchmarkTenth](../MAATSO10/BenchmarkTenth.lean) setzt die geometrischen und skalaren Teile zum globalen Satz zusammen.

## 4. Zusätzliche Tests der Kopplungsgrenzen

Nach der ursprünglichen Rechnung wurde die Trennstelle auf $N=1.137$ verschoben. Bei $\kappa=3.56$ gilt dort $K_\kappa>0.1$. Für kleinere $N$ und größere $\kappa$ bleibt der Vergleich gültig. Im äußeren Bereich genügt

$$
W_\kappa \ge 3(N-1)^2-0.148^2\left(\frac8\kappa+\frac{2N}{9}\right).
$$

Am neuen Rand ist diese Schranke für $\kappa=3.56$ größer als $0.00155$. Für $N\ge1.137$ wächst sie mit $N$. Lean beweist die hinreichende Bedingung $\kappa\ge3.56$ einschließlich des Randpunkts. Dies verbessert die frühere hinreichende Wahl $144/37\approx3.892$.

In einer separaten Suche auf dem Cayley-Strahl wurde $X=-129\Phi/500$ ausgewählt. Für $\kappa=0.764532$ und das optimal gewählte $Y_*$ ergibt die exakte rationale Rechnung eine negative Energie von ungefähr $-3.66\cdot10^{-8}$. Die Monotonie von $K_\kappa$ in $\kappa$ liefert dasselbe Vorzeichen für alle kleineren nichtnegativen Werte, jeweils bei dem zugehörigen $Y_*$. Auswahl und Schranken waren explorativ. Die abschließenden Ungleichungen sind exakt bewiesen.

## 5. Prüfpunkte und Grenzen

| Aussage | Lean-Name |
|---|---|
| Geometrische Abschätzungen | MAAT.Cone.cone_estimates |
| Konstantes $K=0.1$ | MAAT.Benchmark.tenth_ground |
| Beide Bereiche bei $\kappa=4$ | MAAT.Benchmark.inner_K und MAAT.Benchmark.outer_four |
| Exakte Minimierermenge bei 4 | MAAT.Benchmark.ground_four |
| Nichtnegativität und Gleichheitsfall ab 3.56 | MAAT.Benchmark.energy_certificate |
| Gegenbeispiel zur globalen Vergleichsungleichung | MAAT.Benchmark.no_uniform_comparison |
| Tiefere Konkurrenz bis 0.764532 | MAAT.Benchmark.failure_range |
| Lokal, aber nicht global bei 1/2 | MAAT.Benchmark.local_but_not_global |
| Vollständiger Vergleich einschließlich Symmetrien und reduzierter Ableitungen | MAAT.Benchmark.benchmark_pair |

Alle sieben neuen Module sind über den Bibliothekseinstieg importiert. Die [Kontrolle mit Brüchen](../tools/benchmark.py) ist unabhängig von der Lean-Beweiskette ausführbar. Der Zweibereichsvorschlag wurde von Christof Krieg als ChatGPT-Zitat eingebracht. Die neue Herleitung, die Erweiterungen und die lokale Prüfung stammen von OpenAI Codex. Eine externe Begutachtung steht aus.

Das Ergebnis betrifft das klassische skalare Potential. Der vollständige dynamische Vergleich der Masseneigenzustände, Quantenschleifen, Tunneldauern und die experimentelle Wahl von $\kappa$ sind eigene Fragen. Der exakte kritische Wert wird hier nicht bestimmt.
