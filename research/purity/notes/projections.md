# Gemeinsame Projektionen und eine obere Schranke von 92/972

Christof Krieg · MAAT · 21. Dezember 2026 · Mit Unterstützung von Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Historische Herleitung mit den damaligen rationalen Konstanten. Die beigefügten Lean-Dateien beziehen sich auf die späteren Verschärfungen.

## 1. Aussage und Normierung

Sei $X$ eine normierte Vierform über $\mathbb R^{10}$ oder $\mathbb C^{10}$ mit orthonormaler aufsteigender Determinantenbasis. Für die auf Spur eins normierten reduzierten Dichtematrizen sei $p_i=\operatorname{tr}(\gamma_i^2)$. Für jedes der beiden Grundfelder ergibt sich nach dem folgenden analytischen Argument

$$
\boxed{89/972\ \le\ \max_{p_1=7/54}p_2\ <\ 92/972=23/243.}
$$

Wir setzen $T=4\gamma_1$, $S=\operatorname{tr}T^2=56/27$, $D=4-S=52/27$ und $W=\|X\wedge X\|^2$. Die alternierende Produktformel aus der [Ergänzung zu Paper I](../../../output/pdf/04_Nine_and_Ten.pdf), Gl. (1), gibt $W=2-2S+36p_2$. Damit ist $972p_2=58+27W$. Der Widerspruchszweig lautet im Folgenden stets $W\ge34/27$. Wir schreiben $t_1\ge\cdots\ge t_{10}=j$ für die Eigenwerte von $T$, $L_i=\sum_{k\le i}t_k$ und $P_i=\sum_{k\le i}(1-t_k)^2$.

Der Zeuge hat in einer orthonormalen Paarbasis $f_i=e_{2i-1}\wedge e_{2i}$ die zehn Koeffizienten von $f_i f_k$, $i<k$, gleich $1/\sqrt{18}$, außer dem Koeffizienten $3/\sqrt{18}$ von $f_1 f_2$. Produkte von Formen bezeichnen Keilprodukte. Vier Besetzungen sind $12/18$, sechs sind $4/18$. Die fünf Beträge in $X^2$ sind dreimal $10/18$ und zweimal $6/18$. Damit gilt $S=56/27$ und $W=31/27$. Das Niveau ist nichtleer und kompakt. Ob außerhalb des Paarmodells ein größerer Wert möglich ist, bleibt offen.

## 2. Die Eingaben für einzelne Achsen

Für unnormierte Zustände setzen wir $N=\|X\|^2$ und benutzen die quadratische Fortsetzung des Einteilchentensors mit Spur $4N$. In der komplexen Konvention ist die Kontraktion antilinear im eingesetzten Vektor und der Hodge-Stern antilinear. Auf einer natürlichen Achse $e$ der Besetzung $t$ schreiben wir $X=A+e B$ und $R=\|A^2\|^2$. Die [Ergänzung zu Paper I](../../../output/pdf/04_Nine_and_Ten.pdf), Abschnitt 3, liefert

$$
R\le (N-t)^2,\quad W-R=4\|AB\|^2\le6t(N-t),\quad
W\le F_1(N,t):=N^2+4Nt-5t^2.
$$

Zum ersten Schritt wählt man die zu $\star_9 A^2$ orthogonale Acht-Ebene. Die Projektion von $A$ darauf erzeugt das gesamte $A^2$. Die komplementäre Paarung liefert die Normschranke. Bei $A^2=0$ ist sie unmittelbar erfüllt. Für den zweiten Schritt testet man $AB$ gegen eine komplementäre Einheitszweiform und benutzt das Dreiformprodukt aus Abschnitt 3 der Ergänzung. Damit gilt auch $4W\le3(4N^2-\operatorname{tr}T^2)$ durch Summieren über alle zehn natürlichen Achsen.

Hier sind die weiteren Eingaben der damaligen Schranke für $N=1$. Mit $T_0=T_A+T_B$, $c=t^2+\operatorname{tr}(T_0T_B)$ und $P=t^2+\operatorname{tr}(T_B^2)$ gelten

$$
\begin{aligned}
W-R&\le4(1-t)(t+G),\quad G=\min(t/2,\sqrt{(4t^2-P)/6}),\\
2R&\le D-8t+2c+4t^2-P,\\
4((1+h)W-hR)&\le3[D+h(8t-2c)+h^2(4t^2-P)],\\
P&\ge t^2+2H(c-t^2)-H^2(S-t^2)+(3t-H(4-t))^2/9 .
\end{aligned}
$$

Die erste Zeile folgt aus demselben Dreiformprodukt, die zweite aus der Neun-Orbital-Schranke für $A$. Die dritte entsteht durch Skalieren der Achse mit $\sqrt{1+h}$, $h\ge-1$. Die vierte folgt aus der Spurabschätzung für $(T_B-H T_0)^2$. Bei $t_1$ wählen wir $(h,H)=(-0.61,1)$, bei $j$ wählen wir $(1.55,-508/4235)$. `extremes` prüft daraus $t_1\le0.7137$ und $j\ge0.1$, im ersten Fall mithilfe des Quadrats $(G-400(1-t_1)/351)^2$.

## 3. Zwei Besetzungen desselben skalierten Zustands

Nach Löschung der Achse $e_{10}$ sei $g=\star_9 A^2$. Wähle eine Gerade $E_1$ in den Achsen 8 und 9 senkrecht zu $g$. Erweitere sie zu einem dreidimensionalen $E_3$ in den Achsen 6 bis 9, ebenfalls senkrecht zu $g$. Das ist wegen der Kodimension von höchstens eins möglich, auch wenn $g=0$. Setze

$$
x=\min_{v\in E_3,\ \|v\|=1}\langle v,T_Av\rangle.
$$

Für jeden solchen Vektor ist $\|\iota_v A^2\|^2=R$, denn der fehlende Anteil wäre die Projektion von $g$ auf $v$. Am Minimum schreibe $A=vC+F$. Auf den acht verbleibenden Achsen ist $\iota_v A^2=2CF$ und $\|CF\|\le\|C\|\|F\|$, wie man durch Testen gegen eine komplementäre Einheits-Einsform sieht. Also $R\le4x(1-j-x)$.

Bei Skalierung von $e_{10}$ mit $\sqrt{s}$, $h=s-1\ge0$, folgen

$$
N'=1+hj,\quad W'=sW-hR,\quad T'_0=sT_0-hT_A.
$$

Schreibe $b$ und $v'$ für die kleinste und die drittkleinste Besetzung des **gesamten** skalierten Zustands. Nach dem Minimaxprinzip auf $E_1\subset E_3$ gilt mit demselben $x$

$$
b\le s t_8-hx,\qquad v'\le s t_6-hx.
$$

Insbesondere ist keine unveränderte Reihenfolge der natürlichen Achsen vorausgesetzt. Auch $2v'\le N'$ folgt aus der Spur, da acht Eigenwerte mindestens $v'$ betragen.

### 3.1 Zwei einfache Schnitte

Mit $q=(b+hx)/s\le t_8$ und $W-R\le6j(1-j)$ gilt für $\alpha\ge0$

$$
(s+\alpha)W\le F_1(1+hj,sq-hx)+4(h+\alpha)x(1-j-x)+6\alpha j(1-j).
$$

Unter $t_8+kj\le c$ maximieren wir die rechte Seite nach Division durch $s+\alpha$ zunächst frei in $x$. Die verbleibende Quadratik in $q$ ist konkav und hat bei $q=c-kj$ positive Ableitung für $0.1\le j\le c/(1+k)$. Am Rand bleibt eine konkave Quadratik in $j$, die am freien Scheitel unter $34/27$ liegt.

| $s$ | $\alpha$ | $k$ | $c$ | Abstand zum Ziel, abgerundet |
|---|---|---|---|---|
| 3.33 | 0.306 | 1.14 | 0.3955 | 0.004069 |
| 5.57 | 0.63 | 2.1 | 0.5336 | 0.0000582 |

Damit gelten $t_8+1.14j>0.3955$ und $t_8+2.1j>0.5336$. Bei diesen beiden Schnitten würde bereits eine separat eingeführte Kopie von $R$ mit derselben unteren Schranke genügen.

### 3.2 Der gemeinsame Schnitt

Setze jetzt $s=2.44$. Im skalierten Zustand skalieren wir eine natürliche Achse der kleinsten Besetzung $b$ erneut mit $\sqrt{\sigma}$, $\sigma=2.07$, $\eta=\sigma-1$. Die Ein-Geraden-Konstruktion aus Abschnitt 3, diesmal für $N',W',b,v'$, ergibt $x_2,R_2$ und $v\le v'$. Dabei ist $\sigma v-\eta x_2$ die tatsächliche kleinste Besetzung nach dem zweiten Schritt und $R_2\le4x_2(N'-b-x_2)$. Der neue Löschwert $R_2$ darf von $R$ abweichen.

$$
\begin{aligned}
\sigma W'&\le F_1(N'+\eta b,\sigma v-\eta x_2)+4\eta x_2(N'-b-x_2),\\
W'&\le G(N',b,v)\\
&:=\frac1{\sigma}\left[\frac95(N'+\eta b)^2+\eta(N'-b)^2
-\frac{20}{4+5\eta}\left(\sigma v-(0.4+0.5\eta)N'+0.1\eta b\right)^2\right].
\end{aligned}
$$

Die letzte Zeile ist die freie Maximierung bei $x_2=\sigma(5v-2b)/(4+5\eta)$. Bei $b\ge0$ und $2v\le N'$ wächst $G$ monoton in $b$ (`grow`). Hier wird die tatsächliche kleinste Besetzung weitergeführt. Damit können wir die folgende gemeinsame Bedingung beweisen.

$$
\boxed{t_6+1.2t_8+1.6j>0.7724.}
$$

Setze $r=(b+hx)/s\le t_8$ und $u=(v+hx)/s\le t_6$. Für beliebiges $z\ge r$ und $\alpha=1.04$ ist

$$
W\le Q(j,z,u):=\max_{\xi\in\mathbb R}
\frac{G(1+hj,sz-h\xi,su-h\xi)+4(h+\alpha)\xi(1-j-\xi)+6\alpha j(1-j)}{s+\alpha}.
$$

Die Monotonie wird nur am tatsächlichen $x$ gebraucht, bevor die konkave Quadratik frei maximiert wird. Die spätere Rechnung [Shared.lean](../lean/Shared.lean) verwendet die gleiche Konstruktion mit geänderten Konstanten.

Bei Verletzung des Schnitts definiere $E=(0.7724-1.6j)/2.2$ und $F=0.7724-2.8j$. Es folgen $r\le t_8\le E$ und $u\le F$. Für $u\le E$ wählen wir $z=E$. Die Funktion $Q(j,E,u)$ ist konkav in $u$ mit positiver Ableitung bei $E$. Für $E<u\le F$ wählen wir $z=(0.7724-1.6j-u)/1.2\ge r$. Jetzt ist die resultierende Quadratik in $u$ konvex. Der größere Endwert genügt. Beide Fälle reduzieren sich auf $Q(j,E,E)$ und $Q(j,j,F)$. Deren freie Maxima in $j$ liegen um mehr als $0.0001336$ bzw. $0.0000503$ unter $34/27$. Insbesondere braucht man keine Vermutung $r\ge j$ oder $u\ge r$ für die Hilfswerte.

## 4. Einordnung des gemeinsamen Tests

Die Löschbedingungen müssen denselben Wert von $R$ zulassen. Einen separaten historischen Vergleich mit schwächeren Tests lassen wir hier aus.

## 5. Von den zehn Besetzungen zu vier führenden Achsen

**Drei plus sieben.** Bezüglich der ersten drei natürlichen Achsen zerlegen wir $X=A+B+C+E$ nach innerem Grad $3,2,1,0$. Die Massen $a,b,c,e$ sind quadrierte Normen, ihre Summe ist eins und $L_3=3a+2b+c$. Setze $p=2\|AE\|$ und $q=2\|BC\|$. Jeder übrige Term von $X^2$ lässt mindestens eine der ersten drei Achsen aus. Summieren der zugehörigen Löschgewichte gibt

$$
W\le(p+q)^2+P_3,\qquad p^2\le4ae,\qquad 3q^2\le16bc.
$$

Beim ersten Produkt multipliziert eine äußere Einsform eine Vierform. Beim zweiten koppelt jede innere Zweiform nur an ihre komplementäre Einsform. Außen wirkt eine Zweiform auf eine Dreiform in sieben Dimensionen, mit quadriertem Normfaktor höchstens $4/3$. Summieren über die drei komplementären Paare und Cauchy–Schwarz ergibt das Resultat.

**Produktargument für die benötigten Dimensionen.** Schreibe eine Einheitszweiform in unitärer Schiefnormalform als Summe disjunkter Paare mit Gewichten $\lambda_i\ge0$. Gruppiere die Monome des zweiten Faktors nach Einzelachsen und vollständig besetzten Paaren. In den hier benutzten Anwendungen ist höchstens ein Paar voll. Ohne volles Paar ist das Normquadrat höchstens das des Eingangs. Bei einem vollen Paar und festen Einzelachsen ergibt sich auf $m$ verfügbaren Paarplätzen

$$
\sum_{i<j}|\lambda_i z_j+\lambda_j z_i|^2
\le\|z\|^2+|\sum_i\lambda_i z_i|^2-2\sum_i|\lambda_i z_i|^2
\le (2-2/m)\|z\|^2
$$

für $m\ge2$ per Cauchy–Schwarz. Für $m=1$ ist das Produkt im Block null. Verschiedene Einzelachsenmuster liefern orthogonale Ausgänge. Sieben äußere Achsen erlauben höchstens drei Paare.

Hieraus und aus gewichteten Quadraten folgt $p+q\le1.785-0.40824L_3$. Im Fall $L_3\ge2.0157$ ist

$$
P_3\le 2(1-0.7137)^2+(1-2.0157+2\cdot0.7137)^2.
$$

Dies folgt durch Expansion der nichtnegativen Defizite $0.7137-t_i$ und Abschätzen der Quadratsumme durch das Quadrat der Summe. Zusammen wäre $W<34/27$. Also $L_3<2.0157$.

**Spektrales Zertifikat.** Nehmen wir $L_4\le2.596$ an. Die 16 nichtnegativen Größen $\ell_0,\dots,\ell_{15}$ sind in Reihenfolge die neun Differenzen $t_i-t_{i+1}$, sodann

$$
0.7137-t_1,\ j-0.1,\ 2.596-L_4,\ 2.0157-L_3,\
t_8+1.14j-0.3955,\ t_8+2.1j-0.5336,\ t_6+1.2t_8+1.6j-0.7724.
$$

Mit den 54 strikt positiven rationalen Gewichten aus `weights.json` gilt auf $\sum_i t_i=4$ identisch

$$
\sum_i t_i^2 + \sum_{(i,k)}w_{ik}\ell_i\ell_k
=\frac{3317162251}{1600000000}
=\frac{56}{27}-\frac{36619223}{43200000000}.
$$

Das ist unmöglich. Als unabhängige Kontrolle der damaligen Produktidentität dient die Auswertung auf den zehn Ecken und 45 Kantenmitten des Spursimplex. Diese 55 Punkte bestimmen jede Quadratik auf der neundimensionalen Spurebene.

Es folgt $L=L_4>2.596$. Für die Summen der jeweils letzten ein, zwei, drei und vier der führenden vier Besetzungen sind $0.5803,1.1686,1.8823,2.596$ untere Schranken. Gegen die Vergleichsfolge $(0.7137,0.7137,0.5883,0.5803)$ ergibt partielle Summation $P_4\le0.5096$ (`four`).

## 6. Eine gemeinsame äußere Richtung in der 4+6-Zerlegung

Die Buchstaben werden lokal neu vergeben. Zerlege $X=A+B+C+F+E$ nach innerem Grad $4,3,2,1,0$ auf den ersten vier natürlichen Achsen. Mit Massen $a,b,c,d,e$ gilt $L=4a+3b+2c+d$. Die Normen der beiden höchsten Blöcke von $X^2$ seien

$$
m=\|2AE+2BF+C^2\|,\qquad v=\|2BE+2CF\|.
$$

Die Summation der Löschgewichte über die ersten vier Achsen zählt die Blöcke vom Grad drei einmal und vom Grad zwei zweimal. Damit folgen $v^2\le P_4$ und $W\le m^2+(v^2+P_4)/2$. Außerdem $m\le 2\sqrt{ae}+2\sqrt{bd}+2c/\sqrt3$. Das folgt durch komplementäre innere Paarung, für den $C^2$-Term mit dem Faktor aus Abschnitt 5 bei höchstens drei Paarplätzen. Gewichtete arithmetisch-geometrische Mittel geben $\sqrt{12}m\le2a+3b+4c+5d+6e=6-L$.

Identifiziere den Grad-vier-Block mit einer äußeren Vierform und bezeichne seine Einheitsrichtung mit $H$, beliebig bei $m=0$. Zerlege $E$ parallel und senkrecht zu $H$ mit Massen $U,R_0$ und $U+R_0=e$. Sei $w_i$ die äußere Einsform von $B$ zur fehlenden inneren Achse $i$. Wie in Paper IV, A.6, ist

$$
h=\sum_i\|\iota_{w_i}H\|^2,\qquad b-h=\sum_i\|w_i H\|^2.
$$

**Neu wird die Richtung $H$ auch für $C^2$ festgehalten.** Bringe $\omega=\star_6 H$ in Schiefnormalform mit drei nichtnegativen Paaramplituden $x,y,l$, wobei $l$ die kleinste sei. Setze $z=l^2$, also $0\le z\le1/3$. Auf jeder der sechs Einzelachsen hat die Abbildung $w\mapsto wH$ quadrierte Singularwerte $x^2,y^2,z$, jeweils zweimal. Das sieht man durch Ausmultiplizieren in der Paarbasis. Daher

$$
h\le (1-z)b.
$$

Die Norm der Paarung $(\alpha,\beta)\mapsto\langle H,\alpha\beta\rangle$ auf äußeren Zweiformen ist die Operatornorm von $\alpha\mapsto\omega\alpha$ nach komplementärer Identifikation. In der komplexen Konvention gilt $\langle H,\alpha\beta\rangle\,\mathrm{vol}=\alpha\beta\,\star_6 H$. Zwei Einzelachsen aus verschiedenen Paaren erhalten als Faktor nur die Amplitude des verbleibenden Paars. Auf den drei vollen Paaren entsteht nach komplementärer Zeilenordnung der Block

$$
\begin{pmatrix}0&l&y\\ l&0&x\\ y&x&0\end{pmatrix}.
$$

Wegen Symmetrie und nichtnegativer Einträge ist sein größter Eigenwert $k$ die Operatornorm, wie der Rayleigh-Quotient nach Betragsbildung zeigt. Er erfüllt $k^3-k=2xyl$ und $k\ge1$ durch Auswertung des charakteristischen Polynoms bei eins. Damit dominiert er die Einzelachsenblöcke. Aus $2xy\le1-z$ und der Monotonie von $r^3-r$ ab eins folgt

$$
k\le K(z)=\frac{\sqrt z+\sqrt{4-3z}}2,\qquad K(z)^3-K(z)=\sqrt z(1-z).
$$

Dies gilt auch bei verschwindenden oder gleichen Paaramplituden. Durch Summation über die sechs komplementären inneren Zweiformindizes ist der projizierte Beitrag von $C^2$ höchstens $kc$.

Die Projektion von $BF$ auf $H$ ist durch $\sqrt{dh}$ beschränkt, da sich die vier Kontraktionen mit den äußeren Dreiformen von $F$ paaren. Der parallele und der senkrechte Anteil von $BE$ sind durch $\sqrt{(b-h)U}$ bzw. $\sqrt{bR_0}$ beschränkt. Für $CF$ testet man gegen eine komplementäre Einheit mit Bigrad $(1,1)$. Deren Singulärwertzerlegung gibt bis zu vier gemischte Paare. Wegen des inneren Grads eins von $F$ ist höchstens ein Paar voll. Abschnitt 5 gibt den quadrierten Faktor $3/2$ für das Produkt der Testform mit $F$, also $\|CF\|^2\le3cd/2$ durch Paarung mit $C$.

Somit gilt für $\tau\ge0$

$$
m+\tau v\le 2\sqrt{aU}+2\sqrt{dh}+kc+
2\tau\sqrt{(b-h)U}+2\tau\sqrt{bR_0}+\tau\sqrt{6cd}.
$$

## 7. Zwei rationale Stützgeraden und Abschluss

Die folgenden Zahlen liefern $m+\tau v\le D_0-\lambda L$.

| $\tau$ | $D_0$ | $\lambda$ | $p$ | $q$ | genutztes Intervall für $v$ |
|---|---|---|---|---|---|
| 0.205 | 1.9846 | 0.364015 | 0.475 | 1.8229 | 0.277 bis 0.508 |
| 0.34 | 2.2645 | 0.445489 | 0.4535 | 1.8393 | 0.508 bis 0.714 |

Hier sind $p,q$ nur Hilfszahlen der Tangentenabschätzung $k\le T(z)=(p+z/p+q+(4-3z)/q)/4$. Definiere

$$
A_0=D_0-4\lambda,\quad
B_0=D_0-3\lambda-\tau^2/D_0,\quad
\beta=\tau^2/(D_0-1/A_0),\quad
Y=B_0-\beta z,\quad J=D_0-\lambda,\quad C_0=D_0-2\lambda-T(z).
$$

Auf $[0,1/3]$ sind $A_0>0$, $B_0>\beta>0$, $Y>0$, $C_0>0$, $JY>1-z$ und

$$
C_0[JY-(1-z)]-\tfrac32\tau^2Y>0.
$$

Die letzte Quadratik ist für die erste Zeile konkav und an beiden Enden positiv. Für die zweite ist sie konvex mit positivem Scheitelwert. Exakte Grenzen stehen im Bruchprotokoll. Da $h\le(1-z)b$, folgt

$$
\begin{aligned}
2\sqrt{dh}&\le \frac{Y}{1-z}h+\frac{1-z}{Y}d
\le B_0 b-\beta(b-h)+\frac{1-z}{Y}d,\\
\tau\sqrt{6cd}&\le C_0 c+\left(J-\frac{1-z}{Y}\right)d .
\end{aligned}
$$

Für die übrigen drei Produkte benutzen wir die oberen Schranken $A_0 a+U/A_0$, $\beta(b-h)+\tau^2 U/\beta$ und $\tau^2 b/D_0+D_0 R_0$. Addition ergibt genau die jeweilige Stützgerade. `Blocks.lean` prüft die Rechnung nach Beseitigung der Nenner, einschließlich der kubischen Vergleichsrechnung für $k$.

Wegen $v^2\le0.5096$ reicht $v\le0.714$. Für $v\le0.277$ ist $W\le (6-2.596)^2/12+(0.5096+0.277^2)/2<34/27$. Auf den beiden übrigen Intervallen verwenden wir

$$
W\le (D_0-2.596\lambda-\tau v)^2+(v^2+0.5096)/2.
$$

Die Klammer ist eine obere Schranke für $m\ge0$. Die Quadratik ist konvex. Die vier Endwerte sind jeweils kleiner als $34/27$. Damit ergibt sich der Widerspruch.

## 8. Prüfstatus

Die Rechnung in §§1–7 ist der analytische Ausgangspunkt vom 21. Dezember. Die [nachfolgende Rechnung](zero.md) verwendet schärfere Konstanten. Die [aktuelle Zuordnung](../README.md) unterscheidet den skalaren Beweis und die Übertragung aus den Koordinaten.

## 9. Wo genau fehlen noch drei Einheiten auf der Skala 972?

Für die weitere Forschung lässt sich die Zielfrage ohne neue Abschätzung schreiben. Setze $\delta=8/3-L$ und bezeichne die Norm des Grad-zwei-Blocks von $X^2$ mit $y$. Definiere die Streuungen innerhalb der beiden Besetzungsgruppen und die beiden Verluste aus Abschnitt 6 durch

$$
\begin{aligned}
U_4&=\sum_{i\le4}(t_i-L/4)^2,&V_6&=\sum_{i>4}(t_i-(4-L)/6)^2,\\
M&=(6-L)^2-12m^2,&R_4&=P_4-v^2-2y^2.
\end{aligned}
$$

Alle vier Größen sind nichtnegativ. $R_4=\sum_{i\le4}((1-t_i)^2-\|A_i^2\|^2)$ ist hier der gesamte Verlust der vier oberen Löschungen. Er unterscheidet sich vom Löschgewicht $R$ der kleinsten Achse. Auf dem festen Reinheitsniveau folgt

$$
U_4+V_6=\frac89\delta-\frac5{12}\delta^2,\qquad
P_4+V_6=4-2L+\frac{56}{27}-\frac{(4-L)^2}{6}.
$$

Insbesondere ist $\delta\ge0$. Aus $W=m^2+v^2+y^2$ ergibt sich die exakte Bilanz

$$
\boxed{12(W-31/27)=16\delta+6v^2-(M+6V_6+6R_4).}
$$

**Offenes Ziel.** Die globale Vermutung ist äquivalent zu $M+6V_6+6R_4\ge16\delta+6v^2$ für jede zulässige Vierform. Die bloße Nichtnegativität der einzelnen Verluste reicht dafür nicht. Bei $\delta=v=0$ folgt die gewünschte Schranke unmittelbar. Der Zeuge aus Abschnitt 1 hat $m^2=25/27$, $y^2=2/9$ und $M=V_6=R_4=0$. Der Fall $\delta=0$ allein erzwingt durch die Streuungsgleichung die beiden konstanten Besetzungsgruppen, aber diese Rechnung allein liefert noch kein $v=0$.

`Defect.lean` prüft die beiden Identitäten, die Äquivalenz und die bedingte Randaussage. Das ist eine Umformulierung des offenen Problems. Ein erster gezielter Angriff kann bei $v=0$ ansetzen und versuchen, die lineare Größe $16\delta$ aus den drei Verlusten zu gewinnen. Für $v\ne0$ muss zusätzlich die gemeinsame Richtung des Grad-drei-Blocks berücksichtigt werden.
