# Die elfte Bedingung für reelle Vierformen in zehn Dimensionen

> Nachtrag zur [zwölften Bedingung](Twelve.md) · Der Vierachsenschnitt schließt den damaligen Kandidaten LastThree aus. Der folgende Text dokumentiert die frühere Rechnung.

**19. Dezember 2026** · Basis `d14edaf` · [Vorige Rechnung](Ten.md) · [Übergabe an Maatis Cloud](Cloud_Eleven.md) · [Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt)

## Ergebnis

Für jede reelle Vierform $X$ auf einem euklidischen Raum der Dimension zehn und **jede** orthogonale Zerlegung $E\oplus F$ der Dimensionen $7+3$ gilt

$$
\boxed{W\le 4NH-\tfrac65 H^2},\qquad
N=\|X\|^2,\quad W=\|X\wedge X\|^2,\quad
H=\sum_{i=8}^{10}\|\iota_i X\|^2 .
$$

Die letzten drei Vektoren des Orthonormalrahmens spannen $F$ auf. Sind die Achsen nach absteigenden Eigenwerten von $T_{ij}=\langle\iota_iX,\iota_jX\rangle$ geordnet, ist $H=\tau_8+\tau_9+\tau_{10}$. Die Wahl der drei kleinsten Werte minimiert $H$ durch das Variationsprinzip. Für die Anwendung in Lean genügt die konkrete Wahl eines geordneten Eigenrahmens.

| Aussage | Stand | Beleg |
|---|---|---|
| Beide Ausschlüsse von Maatis Cloud und die Schranke mit $2/5$ | Im Vierformmodell bewiesen | [Cloud-Lemmata](../MAATSO10/CloudEleven.lean) · [Transfer](../MAATSO10/Eleven.lean) |
| Korrektur $6/5$ und zusätzliche Schranke mit $L$ | Im Vierformmodell bewiesen | [Hauptsatz](../MAATSO10/Eleven.lean) · [Gemeinsame Schranke](../MAATSO10/ElevenJoint.lean) |
| Konstantes $K\ge0.03517$, vorher $0.0355$ | Exakte Grundmenge im festen Beispiel | [`constant`](../MAATSO10/ElevenResult.lean) |
| Zwei Felder bei $\kappa\ge1.16$, vorher $1.17$ | Exakte Grundmenge im festen Beispiel | [`two_field` und `interval`](../MAATSO10/ElevenResult.lean) |
| Erste Ersatzdaten mit denselben sechs Skalaren | Durch gemeinsamen Blocktest ausgeschlossen | [Versuch](../MAATSO10/ElevenNext.lean) · [Gegenbeweis](../MAATSO10/ElevenWeighted.lean) |
| Zweite Ersatzdaten mit $H=0.216$ bei $N=1$ | Skalare Tests bestanden, Realisierbarkeit offen | [`LastThree`](../MAATSO10/ElevenChallenge.lean) |

Die beste quadratische Korrektur, die Stabilität bei $K=0.03$ und die Gleichheit $\kappa_*=\kappa_{\mathrm{C}}$ bleiben offen. Die Resultate gehören zur Forschungserweiterung. Paper v1.1 bleibt unverändert.

## 1. Versuch der Widerlegung

Schreibe $X_j$ für die Anteile mit genau $j$ Indizes in $F$. Hier bezeichnen $a,b,c,d$ die quadrierten Normen von $X_0,\ldots,X_3$. Im Abschnitt 4 erhalten die Potentialparameter eigene Namen. Für $Y=X\wedge X$ setze $m_j=\|Y_j\|^2$, $w_i=\|\iota_iY\|^2$ und $L=\sum_{i=1}^7 w_i$. Wegen $\dim E=7$ ist $Y_0=0$. Der mögliche Faktor zwei im äußeren Produkt und die Vielfachheiten der Achsen sind wesentlich. Es gilt exakt

$$
N=a+b+c+d,\quad H=b+2c+3d,\quad
W=m_1+m_2+m_3,\quad L=7m_1+6m_2+5m_3 .
$$

Aus $Y_1=2X_0\wedge X_1$ folgt $m_1\le4ab$. Wenn $2H\le N$, ist $b\le H\le N/2$ und damit

$$
L-6W=m_1-m_3\le m_1\le4ab\le4H(N-H).
$$

Für das [alte Spektrum](Cloud_Ten.md) ergibt sich $0.703\le m_1\le0.440496$. Der zweite Weg nutzt allein $N=1$, $H=0.126$ und liefert $W\le0.4976496$ mit Clouds Korrektur oder $W\le0.4849488$ mit der neuen. Beide widersprechen $W=0.71$. Der [formale Ausschluss](../MAATSO10/Eleven.lean) `further_impossible` berücksichtigt auch die Feldamplitude $39/40$ aus dem früheren Versuch. Die Voraussetzung $2H\le N$ betrifft nur die angegebene obere Schranke für $m_1$.

## 2. Die empfindliche Produktnorm

Für $A\in\Lambda^4 E$ und $\beta\in\Lambda^2 E$ gilt $\|A\wedge\beta\|\le\|A\|\|\beta\|$. Bei verschwindendem Produkt ist dies klar. Andernfalls ist das Hodge-Dual von $A\wedge\beta$ in sieben Dimensionen eine Einsform. Wähle eine Einheitsachse parallel zu ihrem metrischen Dual. Die ganze Sechsform liegt dann auf der senkrechten Sechserebene. Dort ist ihr Betrag die Hodge-Paarung der Einschränkungen, die durch Cauchy–Schwarz beschränkt ist. Orthogonale Einschränkung vergrößert keine der beiden Normen. Für $\beta=e_{56}$ und $A=e_{1234}$ tritt Gleichheit ein.

Für Grad drei ist das Produkt bereits eine Spitzenform, für Grad eins reicht die Wahl der Achse entlang der Einsform. Die äußeren Indexmengen in $F$ bleiben orthogonal. Deshalb dürfen die Hilfsrahmen in $E$ je Summand verschieden sein. Beim Quadrat einer Summe **innerhalb** eines Blocks ist dagegen ein Mischterm nötig.

Als Negativkontrolle scheitert die analoge Behauptung in Dimension acht. Mit $f_i=e_{2i-1,2i}$, $A=\sum_{1\le i<j\le4} f_i\wedge f_j$, $\beta=\sum_{i=1}^4 f_i$ gilt $\|A\wedge\beta\|^2=36>24=\|A\|^2\|\beta\|^2$. Jeder der vier Dreierprodukte hat Koeffizient drei.

**Formaler Weg.** [TailPieces](../MAATSO10/TailPieces.lean) polarisiert das äußere Quadrat in den ursprünglichen Koordinaten. `mix` stellt $2X\wedge Y$ dar. [TailSlice](../MAATSO10/TailSlice.lean) ergänzt zu Vierformen mit festen äußeren Indizes. Bei einem im Produkt belegten und einem gemeinsam fehlenden Index liefert `missing_product` über [`submass`](../MAATSO10/Hyperplane.lean) die Konstante vier für die quadrierte Norm von `mix`. Das deckt die Grade zwei und drei ab. `triple_product` behandelt Grad eins. [TailBlocks](../MAATSO10/TailBlocks.lean), [TailMass](../MAATSO10/TailMass.lean) und [TailEstimates](../MAATSO10/TailEstimates.lean) liefern die Komponenten, Zählungen und Normschranken. Die Hodge-Argumentation erklärt die Geometrie, Lean nutzt die äquivalente Koordinatenabschätzung.

## 3. Von zwei Fünfteln zu sechs Fünfteln

Für $U=X_1+X_2+X_3$ mit $u=b+c+d$ geben die [Dreiviertelschranke](../MAATSO10/SharpWedge.lean) und [`defect_cap`](../MAATSO10/TenResult.lean) die Schranke $W(U)\le9u^2/5$. Young liefert $W\le4aH+18u^2/5$. Die Differenz zur Obergrenze von Cloud ist $(2/5)(H-u)(9u-H)\ge0$. Alle sechs ursprünglichen Sätze sind in `joint`, `cloud`, `rest_bound`, `joint_rejected` und `spectrum_rejected` eingebunden.

Für die Verbesserung bleiben die beiden Restblöcke getrennt. Schreibe $Q_j=\|(U\wedge U)_j\|^2$ für $j=2,3$. Produkte von $X_3$ mit $U$ sowie $X_2\wedge X_2$ verschwinden. Daher gilt für alle $t\ge0$

$$
5(Q_2+tQ_3)\le9(b+tc)^2 .
$$

Dies folgt durch Anwendung auf $X_1+\sqrt t X_2$. Für die drei Anteile von $X_1$ mit Massen $b_i$ ist ferner $Q_2\le4\sum_{i<j} b_i b_j\le4b^2/3$. Die Paarprodukte enthalten je zwei feste äußere Indizes und haben einen fehlenden Index. Mit Young-Gewichten eins und zwei folgt

$$
m_2\le8ac+2Q_2,\qquad m_3\le12ad+\tfrac32 Q_3 .
$$

Die Kombination der Paarschätzung mit dem skalierten Test ergibt
$2Q_2+\tfrac32Q_3\le2.8b^2+7.2bc+3.2c^2$.
Für die vier Bereiche $c\le b/10$, $b/10<c\le b/4$, $b/4<c\le2b/5$ und $c>2b/5$ verwendet [`correction`](../MAATSO10/Eleven.lean) der Reihe nach $t=6,3,3/2,1$. Man multipliziert $Q_2+tQ_3\le9(b+tc)^2/5$ mit $3/(2t)$ und ergänzt den Rest mit $Q_2\le4b^2/3$. Es wird nie durch $b$ dividiert. Nach Addition fehlen zur behaupteten Obergrenze nur noch die nichtnegativen Terme $(44bd+28cd+6d^2)/5$.

Damit erzwingt $N=1$, $W=0.71$ die notwendige Bedingung

$$
H\ge\frac{4-\sqrt{16-4(6/5)(0.71)}}{12/5}
\approx0.1881163256 .
$$

`new_test` beweist die gerundete strikte Folgerung $H>0.188$. Ein [weiterer Test](../MAATSO10/ElevenJoint.lean) behält die sieben Achsenmassen bei. Wegen $13W-L=6m_1+7m_2+8m_3$ liefern Young-Gewichte $5/7,5/4$ und die drei Resttests $t=5,2,1$

$$
13W-L\le24NH,\qquad 7W\le24NH+6\tau_7(N-\tau_7).
$$

**Grenzen der Verbesserung.** Im festen Rahmen zeigt $\sqrt{1-h}\,e_{1234}+\sqrt h\,e_{5678}$ mit $H=h$, $W=4h(1-h)$, dass die führende Vier bei beliebigen Schnitten scharf ist. Nach Sortierung ändert sich hier $H$. Für die quadratische Korrektur setzt $X=\sum_{1\le i<j\le5} f_i\wedge f_j$ eine Grenze. Es hat $N=10$, $T=4I$, $H=12$ und $W=5\cdot6^2=180$. Also kann ein universeller Faktor vor $-H^2$ höchstens $25/12$ sein. Diese obere Grenze ist [exakt nachgerechnet](../tools/check_eleventh.py), die Optimalität bleibt offen.

## 4. Globale Rechnung für das feste Beispiel

Es gelten $v=1$, $\lambda=3$, $a_V=0.08355109347883612$, $b_V=0.14786264428575807$, $C=\mathrm{tr}(Q^3)$ mit ungeordneten Paaren, $D=4N^2-\mathrm{tr}(T^2)$ und $P=2D-W$. Für das Zweifeldmodell gelten außerdem $M=6$, $g=3$. Das reduzierte Potential lautet

$$
\widehat V_K=3(N-1)^2+a_VP+b_VC+KC^2,\qquad
K_{\mathrm{eff}}(N)=\frac{9\kappa}{8(36+\kappa N)} .
$$

Für eine global nächstgelegene einfache Einheitsvierform $x$ setze $R=\langle X,x\rangle^2$. Der [Transfer](../MAATSO10/ElevenResult.lean) `eleven_nearest` beweist

$$
R\le0.44N\quad\Longrightarrow\quad P\ge1.962N^2 .
$$

Hier wird ein Eigenrahmen für den spektralen Teil und ein an $x$ angepasster Rahmen für die Skalierung benutzt. Beide Auswertungen betreffen dasselbe $X$. Vier [rationale Zertifikate](../MAATSO10/ElevenProducts.lean) kombinieren die neue Schranke mit den früheren Achsenabschätzungen und der [Skalierung der einfachen Komponente](Ten.md).

| Bereich von $R/N$ für $N>0$ | Skalierungswerte | Positive Summanden |
|---|---|---:|
| $[0,0.22]$ | $0.75$ | 67 |
| $[0.22,0.26]$ | $0.5$ | 65 |
| $[0.26,0.30]$ | $0.45$ | 63 |
| $[0.30,0.44]$ | $0.25,0.45$ | 67 |

Die Auswahl der Intervalle und Gewichte war explorativ. Lean prüft die exakten Identitäten ohne Optimierer. Die unabhängige arithmetische Kontrolle prüft jeweils 66 quadratische Koeffizienten nach Elimination von $N$ sowie den Koeffizienten von $W$. Diese vier Zertifikate benötigen weder die zusätzliche Dreiachsenskalierung noch die offene geometrische Herleitung von (G) aus der zehnten Rechnung.

Angenommen, außerhalb der Bahn gelte $\widehat V_K\le0$ bei $P>0$. Quadratische Ergänzung ergibt $3(N-1)^2+a_VP\le b_V^2 J$ mit $J=1/(4\cdot0.03517)$ bzw. $J=8/1.16+2N/9$. Für $P\ge1.962N^2$ wäre die Differenz für alle reellen $N$ positiv. Die beiden Minimalwerte überschreiten $0.0000219$ bzw. $0.0000434$. Damit folgt $R>0.44N$. Aus $8R(N-R)\le P$ folgt $R\ge0.56N$, denn im Zwischenbereich ist $8R(N-R)>1.9712N^2$.

Die übrigen Schritte `radius` und `positive` liefern $R>0.49$, $N\le1.25$ und $K\ge0.03$ für den jeweils eingesetzten Koeffizienten. Für $N\le1.1$ gilt sogar $K\ge0.035$, sodass [`Ten.large`](../MAATSO10/TenCost.lean) greift. Für $N>1.1$ erhält man $\sqrt R\ge0.84$ und benutzt [`Ten.Window.large`](../MAATSO10/TenWindow.lean). Der Fall $P=0$ wird gesondert behandelt.

Folglich ist die einfache Einheitsbahn genau die Grundmenge für konstantes $K\ge0.03517$. Für $\kappa\ge1.16$ ist die Grundmenge im vollen Modell dieselbe Bahn mit schwerem Feld null. Die [Schwellenlogik](KappaStar.md) liefert

$$
0.76453729957994237228<\kappa_{\mathrm{C}}\le\kappa_*<1.16 .
$$

Diese hinreichenden Werte sind keine Vorhersagen für eine physikalisch bevorzugte Kopplung.

## 5. Ein gescheiterter Ersatz und eine neue Herausforderung

**Erster Versuch.** [Retuned](../MAATSO10/ElevenNext.lean) lässt $r,z,C,D,W,P$ des alten Beispiels unverändert. Bei $N=1$ ergibt die geänderte Verteilung $H=0.193$ und $G=L-6W=0.35$. Die projizierten Tests einschließlich der Schranken aus Abschnitt 3 lassen $W=0.71$ zu. Die Zwischenwerte müssen aber zusammenpassen.

Das [gewichtete Zertifikat](../MAATSO10/ElevenWeighted.lean) verwendet $m_1\ge G$, also $b\ge0.0875$, und die Gewichte $0.65,1,1.35$ für $m_1,m_2,m_3$. Die Summe ist $W-0.35G$. Young mit $0.52,1$ sowie der Resttest bei $t=1.8$ liefern

$$
W\le 0.65(4ab)+1.52(4ac)+2.7(4ad)
+(1+25/13-1.5)\tfrac43 b^2
+2.7(b+1.8c)^2+0.35G .
$$

Mit $e=b-0.0875$, $e+2c+3d=0.1055$ hat die Differenz von $0.699$ und der rechten Seite nach Homogenisierung nur nichtnegative Koeffizienten in $e,c,d$. Damit scheitert der Versuch. Lean prüft die homogene Version für $N>0$. Das widerlegt diese gemeinsamen Daten, keine beliebige Neuverteilung der sechs Skalare.

**Zweiter Versuch.** [LastThree](../MAATSO10/ElevenChallenge.lean) verwendet neue Werte. Alle Angaben gelten zuerst bei $N=1$.

```text
tau = (0.866,0.866,0.495,0.495,0.495,0.495,0.072,0.072,0.072,0.072)
w   = (0.695,0.695,0.707,0.707,0.707,0.707,0.3655,0.3655,0.3655,0.3655)
r = 0.548      z = 0.57           C = -2.4
D = 1.499252   W = 0.71           P = 2.288504
s0 = 0.028     s1 = 0.003         s2 = 0.668696
WZ = 0.442     beta = 0.075408512
H = 0.216      L = 4.5835         G = 0.3235
(a,b,c,d) = (0.831,0.128,0.035,0.006)
(m1,m2,m3) = (0.4035,0.2265,0.08)
(Q2,Q3) = (0.020,0.021)
```

Hier sind $s_j$ die Restmassen im an die beste einfache Richtung angepassten Rahmen aus [Ten.md](Ten.md). Die vier Massen $a,b,c,d$ beziehen sich auf den gewählten minimalen $7+3$-Schnitt im Eigenrahmen. Die beiden Zerlegungen sind verschieden. Es gilt $W\le0.8080128$ nach der neuen Schranke, und $13W-L=4.6465\le5.184$. Die expliziten Daten erfüllen auch die quadrierten Dreiecksbedingungen $(m_2-4ac-Q_2)^2\le16acQ_2$ und $(m_3-4ad-Q_3)^2\le16adQ_3$ sowie die Restskalierung für alle $t\ge0$.

Nach Multiplikation der Feldamplitude mit $39/40$ ist $N=0.950625$. $r$ skaliert linear, $z,\tau_i,H,s_j$ und die vier Blockmassen quadratisch, $C$ kubisch und $D,P,W,w_i,m_j,Q_j$ quartisch. Bei $K=0.03$ beträgt die skalare Energie dann ungefähr $-0.000362772059$. Lean beweist die strikte Grenze $-0.00036$ für die **skalaren** Daten. `axes`, `gaps`, `obstruction`, `passes` und `sectors` enthalten die genauen Testaussagen. Zusätzlich kontrolliert Python die projizierten Ungleichungen für alle 120 Koordinatentripel. Die angegebenen Zwischenwerte sind nur für einen gewählten minimalen Schnitt geprüft.

**Offen bleibt die gemeinsame Realisierbarkeit.** Insbesondere ist das vierdimensional entartete Eigenraumstück bei $\tau=0.072$ interessant. Jeder Dreischnitt darin hat gleiches $H$, während die $w_i$ unter Drehung vom ganzen Tensor des äußeren Quadrats abhängen. Die Diagonale allein legt ihn nicht fest. Ein sinnvoller nächster Test wäre, die zulässigen Blockmassen mehrerer solcher Schnitte aus derselben Vierform abzuleiten.

## 6. Reproduktion und Herkunft

Eingang `MAAT_Eleventh.zip`, SHA-256 `7d858e473640bf81d6716f2356eb76ab2fc8d19326dc4e74c3e510e68aace3c9`. Die geometrische Idee für $2/5$ und die sechs skalaren Sätze stammen aus der von Christof übermittelten Cloud-Notiz. [CloudEleven](../MAATSO10/CloudEleven.lean) übernimmt den Lean-Text der Vorlage. Ihre sechs Axiomenabfragen stehen im gemeinsamen [Audit](../tools/Audit.lean). Die Originaldatei lief auch separat unter Lean 4.24.0, ebenso die 156 ganzzahligen Tests der Vorlage. Die weitere Herleitung, Verschärfung und Gegenprüfung entstanden bei der lokalen Arbeit mit Codex.

Die [Buildprotokolle](../logs/primary.txt) dokumentieren zwei stufenweise Builds mit eigener Projektausgabe und gemeinsamem Werkzeugstand. 182 unveränderte Module der Basis wurden je Build wiederverwendet. Hinzu kommen 13 neu kompilierte Module und 113 neue Axiomenabfragen. Für die vollständige Neuausführung im Projektverzeichnis siehe [README](../README.de.md). Die Datei [check_eleventh.py](../tools/check_eleventh.py) benötigt nur die Python-Standardbibliothek.

```sh
shasum -a 256 -c SHA256SUMS
python3 tools/check_audit.py
python3 -B tools/check_eleventh.py
sh tools/check.sh
```

Die [rationalen Kontrollen](../logs/eleventh.txt) enthalten auch 300 Produkttests und 7 200 Schnitte an 60 ganzzahligen Vierformen. Das erneute Bauen aktualisiert Protokolle, deshalb erfolgt die Prüfsummenkontrolle zuerst.
