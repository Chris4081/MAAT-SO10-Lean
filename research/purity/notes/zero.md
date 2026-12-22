# Die Defektbilanz bei verschwindendem Grad-drei-Anteil

Christof Krieg · MAAT · 21. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind. Die Kandidatennummern und offenen Fragen beziehen sich auf den jeweiligen Rechenstand.

## 1. Aussage und Geltungsbereich

Sei $X$ eine normierte Vierform über $\mathbb R$ oder $\mathbb C$ in zehn Dimensionen. Die geordneten äußeren Basismonome haben Norm eins. Produkte bedeuten Keilprodukte. Wir setzen $T=4\gamma_1$, $S=\mathrm{tr}(T^2)=56/27$, also $p_1=7/54$, und $W=\|X^2\|^2$. Für die auf Spur eins normierte Zweiteilchenmatrix gilt $972p_2=58+27W$, siehe [Vorarbeit](projections.md), §1. Es seien $t_1\ge\cdots\ge t_{10}=j$ die Besetzungen. Wähle die ersten vier natürlichen Achsen als inneren Raum. Bei Gleichständen gilt der Beweis für jede solche Wahl. Setze $L=\sum_{i=1}^4t_i$ und $\delta=8/3-L$.

Wir zerlegen $X=A+B+C+F+E$ nach innerem Grad $4,3,2,1,0$. Die zugehörigen Normquadrate heißen $a,b,c,d,e$. Dann sind $a+b+c+d+e=1$ und $4a+3b+2c+d=L$. Das Quadrat hat genau drei mögliche Blöcke mit Normen

$$
m=\|2AE+C^2+2BF\|,\quad v=\|2BE+2CF\|,\quad y=\|2CE+F^2\|.
$$

**Ergebnis des Beweisentwurfs.** Für jeden solchen Zustand gilt

$$
\boxed{W_0:=W-v^2=m^2+y^2\le31/27,\qquad 972p_2\le89+27v^2.}
$$

Für $\delta\ge1/50$ ist die erste Ungleichung strikt. Auf der Menge $v=0$ ist das Maximum exakt $89/972$. Der Zeuge ist $X=(3 f_1f_2+\sum'_{i<k} f_i f_k)/\sqrt{18}$ mit $f_i=e_{2i-1}e_{2i}$, wobei die gestrichene Summe das Paar $(1,2)$ auslässt. Vier Besetzungen sind $2/3$, sechs sind $2/9$. Die fünf Beträge in $X^2$ sind dreimal $10/18$ und zweimal $6/18$. Das ergibt $v=0$ und $W=31/27$.

Für die Streuungen $U_4=\sum_{i\le4}(t_i-L/4)^2$ und $V_6=\sum_{i>4}(t_i-(4-L)/6)^2$ gilt
$$
t^2:=U_4+V_6=8\delta/9-5\delta^2/12,\qquad t\ge0,\quad\delta\ge0.
$$
Mit $P_4=\sum_{i\le4}(1-t_i)^2$, $M=(6-L)^2-12m^2$ und $R_4=P_4-v^2-2y^2$ liefert Ausmultiplizieren
$$
12(W-31/27)=16\delta+6v^2-M-6V_6-6R_4.
$$
Damit beweisen wir $16\delta\le M+6V_6+6R_4+6v^2$. Bei $v=0$ ist dies die gesuchte Bilanz. Für den vollen Satz wären auf der rechten Seite stattdessen $-6v^2$ nötig. Die Differenz ist $12v^2$.

## 2. Die Löschung auf beliebigen Achsen und der Vorschlag aus Cloud91885

Sei $u$ ein beliebiger Einheitsvektor und $X_u$ die orthogonale Projektion auf die vierte äußere Potenz von $u^\perp$. Dann ist $\|X_u\|^2=1-\langle u,Tu\rangle$. Äußere Potenzen der Projektion respektieren das Produkt. In neun Dimensionen ist $\star X_u^2$ ein Vektor. Falls er ungleich null ist, projiziere nochmals auf den zu ihm orthogonalen Achtraum. Das lässt die Achtform unverändert. Dort ist der Koeffizient des Quadrats das Skalarprodukt der projizierten Vierform mit ihrem Hodge-Dual bis auf Konjugation. Cauchy–Schwarz ergibt
$$
\|X_u^2\|^2\le(1-\langle u,Tu\rangle)^2.
$$
Bei Null ist die Aussage unmittelbar. Im komplexen Fall sind Hodge-Stern und Einsetzung in die Kontraktion antilinear. Keine Natürlichkeit von $u$ geht hier ein.

Links steht $\|\iota_u\star X^2\|^2$, eine hermitesche quadratische Form. Ihre Spur über einen $k$-Raum zählt jedes Monom mit $r$ inneren Indizes genau $k-r$ Mal. Diagonalisiere die Kompression von $T$ und stelle dann **gleiche Diagonaleinträge** her. Alle Eigenwerte bleiben erhalten. Bei vier Achsen dienen die Zeilen der Hadamard-Matrix geteilt durch zwei. Bei drei absteigenden Eigenwerten $a',b',c'$ wähle
$$
x^2=(a'+b'-2c')/[3(a'-c')],\qquad h^2=1-x^2.
$$
Bei gleichen Eigenwerten genügt $x=1$. Die drei Zeilen sind $(x,0,h)$ und $(-h,\pm1,x)/\sqrt2$. Diese reellen Drehungen funktionieren auch in einer komplexen Eigenbasis. Die Löschungen werden nur für diesen Schritt gedreht. Die beiden Dimensionen benötigen keine gemeinsame Drehung. Summieren ergibt bei Spur $L_k$ die Obergrenze $(k-L_k)^2/k$. Insbesondere
$$
v^2+2y^2\le(4-L)^2/4,\qquad R_4\ge U_4.
$$
Diesen Teil des Vorschlags konnte ich nicht widerlegen. Hodge.lean prüft den Normschritt und Balance.lean die Basisrechnungen einschließlich Summation einer beliebigen reellen quadratischen Form auf diesen Zeilen. Die äußere Algebra und die Identifikation mit der Spur stehen hier analytisch.

**Zwei statt vier Achsen.** Die innere Zweiform in $\star X^2$ hat Singularwerte $\alpha,\alpha,\beta,\beta$ mit $\alpha\ge\beta$ und $y^2=\alpha^2+\beta^2$. Es gibt einen führenden rechten Singulärvektor unter den ersten drei Achsen, weil $2+3>4$. Hier ist bei antilinearer Kontraktion der konjugierte Unterraum gemeint. Wähle in den ersten drei Achsen eine Ebene, die diesen Vektor und die erste Achse enthält. Bei Kollinearität kann man frei ergänzen. Ihre Kontraktionsspur ist mindestens $\alpha^2+\beta^2$, ihre Besetzung mindestens $t_1+t_3$. Der gemischte Block fügt eine nichtnegative Spur hinzu. Gleiche die beiden diagonalen Einträge durch eine Drehung um $\pi/4$ in einer Eigenbasis der Kompression an. Es folgt
$$
y^2\le(2-t_1-t_3)^2/2\le(1-t_1)^2+(1-t_3)^2.
$$
Die Verbesserung gegenüber der letzten Summe beträgt $(t_1-t_3)^2/2$. Bei $v=0$ ist die Zweiebenenschranke mindestens so stark wie die Vierachsenabschätzung, denn $t_1+t_3\ge L/2$. Bei $v>0$ sollte man beide Schranken behalten. Die folgende Rechnung benötigt nur die Vierachsenabschätzung.

## 3. Zwei Spektralrechnungen mit verschiedenen Zielwerten

Die früheren Produktlemmata und der Minimaxschritt stehen in der [Vorarbeit](projections.md), §§2–7 und in Abschnitt 3 der [Ergänzung zu Paper I](../../../output/pdf/04_Nine_and_Ten.pdf). Die Zahlen der Vorarbeit werden hier ersetzt.

**Für die Bilanz.** Bei $W\ge31/27$ gilt $L>2.36$. Hier sind die Eingaben für Level.lean. Für die erste Achse verwende die Skalierung $h=-0.7$ und den Spurparameter 1 in §2. Für die letzte gilt $W\le1+4j-5j^2$. Es folgen $t_1\le0.756$ und $j\ge0.038$. Der erste Schnitt aus §3.1 mit Skalierung 6.44 und Gewicht 0.737 liefert $t_8+1.8j>0.434$.

Eine weitere gemeinsame Projektion ist nötig. Lösche die letzte Achse und spalte die verbleibende Form als $e_1 B'+C'$ mit Massen $x,z'$ auf. Dann $x+z'=1-j$ und $x\ge t_1-j$. Setze $R=\|(e_1 B'+C')^2\|^2$. Bei $x\le z'$ wähle $x'=(1-j)/2$. Bei $x>z'$ teste $B'C'$ gegen die komplementäre Einheitsachse in acht Dimensionen. Nenne deren Besetzung in $C'$ gleich $\ell$, bei verschwindendem Produkt kann die Achse beliebig sein. Dann $\|B'C'\|^2\le x(z'-\ell)$ und $\|C'^2\|^2\le4\ell(z'-\ell)$ durch Aufspaltung auf dieser Achse. Hieraus $R\le4xz'$ und wir setzen $x'=x$. In beiden Fällen
$$
x'\ge t_1-j,\quad W-6j(1-j)\le R\le4x'(1-j-x').
$$
Daraus folgt $t_1\le0.555+2.25j$. Die neun Ordnungsdifferenzen und die fünf Schlupfgrößen aus diesen vier Grenzen und $L\le2.36$ erzeugen mit den exakt rekonstruierten Gewichten in occ_weights.json einen Widerspruch zu $S=56/27$. Occupations.lean prüft die Polynomidentität. Es genügt also $\delta\le23/75$ zu betrachten.

**Für die unbeschränkte globale Grenze.** Bound.lean verbindet Clouds Originalmodule mit den Achsenrechnungen und den neuen Löschungen. Es ergibt sich $W<251/200$, also $972p_2<91.885$. Eine weitere Wahl der Schnitte ergibt
$$
W<94/75,\qquad \boxed{972p_2<91.84}.
$$
Im Widerspruchszweig $W\ge94/75$ haben wir $t_1\le0.71616$, $j\ge0.09$, $L_3<2.01247$ und
$$
t_8+1.14j>0.39463,\quad t_8+2.1j>0.52964,\quad t_6+1.2t_8+1.6j>0.76727.
$$
Die ersten beiden Paare aus Skala und Gewicht sind $(3.38,0.313)$ und $(5.57,0.63)$. Der verschachtelte Schritt verwendet 2.44, 2.07 und 1.04 wie in der Vorarbeit. NewProducts.lean schließt $L\le2.5905$ durch 54 rationale Produkte aus. Für $L\ge2.5905$ gilt $W\le m^2+v^2/2+(4-L)^2/8$. Bis $v=0.26$ benutze $12m^2\le(6-L)^2$. Auf den folgenden Intervallen gilt $m+\tau v\le D_0-\lambda L$.

| Intervall für $v$ | $\tau$ | $D_0$ | $\lambda$ |
|---|---:|---:|---:|
| 0.26 bis 0.453 | 0.18 | 1.9357 | 0.349303 |
| 0.453 bis 0.525 | 0.26 | 2.09570 | 0.396864 |
| 0.525 bis 0.59 | 0.31 | 2.200302 | 0.427172 |
| 0.59 bis 0.705 | 0.40 | 2.391293 | 0.481126 |

Wie in §7 der Vorarbeit genügen Endpunkte durch Konvexität. Die Löschung erzwingt $v\le0.705$. Die vier Stützen und der Abschluss sind in NewSupports.lean und NewFinish.lean nachgerechnet. Das Gesamtresultat steht in NewBound.lean. Der neue Beweis für $W_0$ wird hierfür nicht benötigt.

## 4. Die beiden geraden Verluste

Für einen Blocktensor $T'$ bezeichne $T'^\circ$ seinen spurlosen Anteil im betreffenden Raum. Alle Matrixnormen in den Streuungen sind Hilbert–Schmidt-Normen. Setze
$$
U_C=\|T_{C,\mathrm{in}}^\circ\|^2,\quad
V_C=\|T_{C,\mathrm{out}}^\circ\|^2,\quad
V=\|(T_{C,\mathrm{out}}+T_E)^\circ\|,\quad Z_e=U_C+V^2,
$$
$$
H_0^2=4c^2/3-\|C^2\|^2,\qquad g^2=ce-\|CE\|^2.
$$
Die beiden Wurzeln werden nichtnegativ gewählt. Mit $D_E=\star_6 E$ ist $T_E=eI-T_{D_E}$, wie direkt aus der Komplementabbildung folgt. Sind $\alpha_i$ die sechs äußeren Zweiformzeilen von $C$, so gilt $\|CE\|^2=\sum_i|\langle\alpha_i,D_E\rangle|^2$. Daher $g^2\ge0$.

**Innere Streuung.** Wähle eine natürliche innere Basis von $C$. Die sechs Zeilen zerfallen in drei komplementäre Paare mit Normquadraten $r_i,s_i$. Die diagonalen Einträge des spurlosen Tensors sind halbe vorzeichenbehaftete Summen der Differenzen $r_i-s_i$ mit orthogonalen Vorzeichenmustern. Also $U_C=\sum_i(r_i-s_i)^2$. Das äußere Zweiformprodukt in sechs Dimensionen hat Norm höchstens $2/\sqrt3$ mal die beiden Normen, siehe §5 der Vorarbeit. Mit $P=\sum_i 2\sqrt{r_i s_i}$ gilt
$$
\|C^2\|\le (2/\sqrt3) P,\qquad P^2+U_C\le c^2.
$$
Die zweite Aussage ist die Dreiecksungleichung für drei Vektoren mit gemeinsamer erster Koordinate $2\sqrt{r_i s_i}$ und je eigener Differenzkoordinate $r_i-s_i$. Die Länge jedes Vektors ist $r_i+s_i$. Insbesondere $U_C\le3H_0^2/4$.

**Äußere Streuung.** Wähle nun eine unitäre Basis der inneren Zweiformen, in der die symmetrische Keilpaarung die Einheitsmatrix wird. Realisiert wird sie durch normierte Summen und mit $\mathrm i$ multiplizierte Differenzen komplementärer Monome mit passendem Vorzeichen. Reelle Formen dürfen hierfür komplexifiziert werden. Dann $C^2=\mathrm{vol}_4\sum_i\alpha_i^2$ und $T_{C,\mathrm{out}}=\sum_i T_{\alpha_i}$. In der Schiefnormalform einer äußeren Zweiform ist
$$
\|\alpha^2\|^2+\|T_\alpha^\circ\|^2=4\|\alpha\|^4/3.
$$
Die Dreiecksungleichung in der direkten Summe beider Räume ergibt $V_C\le H_0^2$. Die Zeilenbasen der beiden Argumente müssen nicht identisch sein.

**Kopplung.** Für normierte $k$-Formen $\alpha,\beta$ gilt
$$
\|T_\alpha-T_\beta\|^2\le2k(1-|\langle\alpha,\beta\rangle|^2).
$$
Die Differenz der Rang-eins-Projektoren hat außerhalb ihres Kerns die Eigenwerte $\pm\sqrt{1-|\langle\alpha,\beta\rangle|^2}$, mit trivialem Nullfall. Wende auf die Spektralzerlegung die lineare Einteilchenreduktion an. Die beiden reduzierten positiven Matrizen haben jeweils Spur $k$, Operatornorm höchstens eins durch die Kontraktionsdefinition und nichtnegatives gegenseitiges Spurprodukt. Das beweist die Formel. Verwende $k=2$ mit den normierten Zeilen von $C$ und $D_E/\sqrt e$. Konvexität der quadrierten Norm mit Gewichten $\|\alpha_i\|^2/c$ liefert
$$
\|eT_{C,\mathrm{out}}-cT_{D_E}\|^2\le4ceg^2,\qquad
cV\le |c-e| H_0+2\sqrt{ce}\,g.
$$
Dazu zerlegt man $c(T_{C,\mathrm{out}}-T_{D_E})$ in $(c-e)T_{C,\mathrm{out}}$ und den gerade geschätzten spurlosen Term. Verschwindende Massen folgen direkt.

## 5. Kleine Defekte bis einschließlich 1/50

Die Diagonalblöcke von $T$ addieren sich nach Sektoren. Die spurlosen Beiträge von $A$ sind null. Für $B$ ist die innere Streuung höchstens $3b^2/4$ durch Komplementbildung, die äußere höchstens $5b^2/6$. Für $F$ lauten die Grenzen $3d^2/4$ und $3d^2/2$ durch Spur und Besetzungsgrenze. Also $t\le\sqrt{Z_e}+1.5(b+d)$ und $Z_e\ge t^2-3t(b+d)$. Die letzte Ungleichung folgt auch ohne Quadrieren einer möglicherweise negativen Untergrenze aus $(t-\sqrt{Z_e})^2\ge0$. Für $\delta\le1/50$ ist $t\le2/15$.

Setze $p=\sqrt{3ae}$, $f_0=\sqrt{3bd}$, $u=\sqrt3\|C^2\|/2$ und $Y=2\|CE\|$. Wegen $\|BF\|\le\sqrt{bd}$ durch komplementäre Zeilen und $\|F^2\|\le d$ aus §6 gilt
$$
W_0\le\tfrac43(p+f_0+u)^2+(Y+d)^2.
$$
Diese Voraussetzungen sind der Kern von Split in Transfer.lean. Für die Konstanten des nächsten Schritts setze
$$
B_0=1/3+\delta/4-b/4-3d/4=e+c/2,\quad
J=10/3+\delta-0.22b-0.66d,\quad I=4/3+\delta-b-0.17d.
$$
Aus $4p\le2a+6e$, $4f_0\le2.78b+4.34d$ und $Y\le0.7075(c+2e)$ folgen
$$
4(p+f_0+c)\le J,\qquad (Y+d)^2+4g^2\le I^2/8-2(c-B_0)^2.
$$
Da $u\le c$, ist $W_0\le Q=J^2/12+I^2/8-2(c-B_0)^2$. Im Zweig $W_0\ge31/27$ erzwingt Ausmultiplizieren zuerst $b+d\le0.06$, dann
$$
Q\le31/27+8\delta/9+5\delta^2/24-0.415(b+d)-2(c-B_0)^2.
$$
Die Quadrate der Abzüge in $J,I$ werden zuerst mit den Faktoren $0.66,1$, dann mit $0.04,0.06$ gegen ihre jeweiligen linearen Abzüge geschätzt. Also $b+d\le0.044$, $|c-B_0|\le0.095$, $0.25c\le e\le0.97c$ und $p+f_0\ge0.70c$. Die rationalen Einzelschritte stehen in Near.lean.

Für $k=1.70,\mu=1.02,K=k-3\mu/4$ gilt auf diesem Intervall $\mu[(c-e)^2+Kce]\le Kc^2$. Gewichtetes Cauchy–Schwarz in §4 ergibt $\mu Z_e\le k H_0^2+4g^2$. Wegen $p+f_0\ge(k-1)c$ ist $\frac43(p+f_0+u)^2+kH_0^2\le\frac43(p+f_0+c)^2$. Damit
$$
W_0\le Q-1.02 Z_e
\le31/27-\tfrac{0.16}{9}\delta+\tfrac{19}{30}\delta^2-0.007(b+d)-2(c-B_0)^2\le31/27.
$$
Insbesondere ist Gleichheit hier nur bei $\delta=b+d=0$ möglich. Der alternative Beweis für $b+d=0$ in Cells.lean arbeitet bis $\delta=0.31$ mit einer eigenen Zerlegung des Verhältnisses $c/(2/3+\delta/2)$.

## 6. Die ungeraden Zeilen und die gemeinsame Richtung

**Äußere Streuung von $F$.** Schreibe $F$ als vier Zeilen aus äußeren Dreiformen. Die skalaren Produkte durch Keilen je zweier Zeilen bilden eine komplex schiefsymmetrische Matrix. Durch einen unitären inneren Basiswechsel besteht sie aus zwei antisymmetrischen Zweierblöcken. Für ein solches Paar $\alpha,\beta$ seien $r,s$ die Massen und $p=\|\alpha\beta\|$. Der spurlose Beitrag ist die Differenz der spurlosen Tensoren von $\alpha$ und $\star\beta$. Für normierte Zeilen haben beide spurlosen Tensoren Normquadrat höchstens $3/2$. Da die beiden Normen verschieden sein können, betrachten wir die **gewichtete Projektordifferenz** $r|\hat\alpha\rangle\langle\hat\alpha|-s|\widehat{\star\beta}\rangle\langle\widehat{\star\beta}|$. Die Summe der Absolutbeträge ihrer Eigenwerte ist $\sqrt{(r+s)^2-4p^2}$, direkt aus der zweidimensionalen Determinante. Reduziere linear, ziehe die Spur ab und verwende die Dreiecksungleichung. Das Normquadrat ist also höchstens $\frac32((r+s)^2-4p^2)$. Addiere beide Paare mit der Dreiecksungleichung und schätze das gemischte Produkt durch das Produkt der Paarmassen ab. Mit $f_*=\|F^2\|$ folgt
$$
f_*^2=4(p_1'^2+p_2'^2)\le d^2,\qquad
\|T_{F,\mathrm{out}}^\circ\|^2\le\tfrac32(d^2-f_*^2).
$$

**Richtung des obersten Blocks.** Identifiziere diesen Block mit einer äußeren Vierform und nenne seine Einheitsrichtung $H$, bei Null beliebig. Sei $z$ die kleinste quadrierte Paaramplitude der Einheitszweiform $\star_6 H$. Es gilt $0\le z\le1/3$. §6 der Vorarbeit gibt
$$
K(z)=\tfrac12(\sqrt z+\sqrt{4-3z}),\quad
\|\iota_w H\|\le\sqrt{1-z}\,\|w\|,\quad
|\langle H,\alpha\beta\rangle|\le K(z)\|\alpha\|\,\|\beta\|
$$
für Einsformen $w$ und Zweiformen $\alpha,\beta$. Insbesondere $K$ wächst auf diesem Intervall. Mit $Q_C=|\langle H,C^2\rangle|$ ergibt die komplementäre Zeilenrechnung aus §4 jetzt $Q_C^2\le K(z)^2(c^2-U_C)$.

**Innere Streuung von $B,F$.** Setze $P=|\langle H,BF\rangle|^2/(1-z)$. Diagonalisiere die Differenz des inneren Lochtensors $bI-T_{B,\mathrm{in}}$ und des inneren Tensors von $F$. Ihre jeweiligen Diagonalen $\lambda_i,\mu_i$ in dieser Basis sind die Normquadrate der Zeilen mit fehlender beziehungsweise vorhandener Achse $i$. Sie summieren sich zu $b,d$. Durch die komplementäre Zeilenpaarung und die Kontraktionsgrenze gilt
$$
\sqrt P\le\sum_i\sqrt{\lambda_i\mu_i}\le\sqrt{bd}.
$$
Cauchy–Schwarz für die Differenzen und Summen der Quadratwurzeln liefert
$$
(\sum_i|\lambda_i-\mu_i|)^2\le(b+d)^2-4P.
$$
Die Summe der Quadrate innerhalb jeder Vorzeichengruppe ist höchstens das Quadrat ihrer Summe. Die Differenz der positiven und negativen Massen ist $b-d$. Nach Spurabzug folgt
$$
\|(T_{B,\mathrm{in}}+T_{F,\mathrm{in}})^\circ\|^2
\le\tfrac34(b-d)^2+2(bd-P).
$$
Diese Abschätzung und die äußere Zeilenabschätzung dürfen in verschiedenen inneren Basen bewiesen werden. Die Normen und die Beträge der Projektionen sind invariant. Das ist die zusätzliche Information, die bei separater Behandlung der Blocknormen verloren geht.

## 7. Reduktion der restlichen Bilanz auf zwei normierte Gruppen

Setze $n=c+e$, $o=b+d$, $s=c/n$, $r=b/o$. Bei verschwindender Gruppenmasse ist der jeweilige Anteil frei in $[0,1]$. Mit $q=Q_C/c$, $w=2\sqrt{s(1-s)}$, $l=\|CE\|/\sqrt{ce}$ und $G^2=1-l^2$ erhält man
$$
0\le q\le K(z),\qquad h^2=4/3-q^2,\qquad
T_e^2\le s^2(1-q^2/K(z)^2)+(|2s-1|h+2(1-s)G)^2.
$$
Hier ist $T_e=\sqrt{Z_e}/n$. Benutzt werden $H_0\le ch$ und die Kopplung aus §4. Bei $ce=0$ setze $l=0,G=1$, bei $c=0$ auch $q=0$. Dann reicht $\|T_E^\circ\|\le\sqrt{4/3}\,e$ aus der Komplementform. Bei $n=0$ setze $T_e=0$.

Für die ungerade Gruppe seien $x=\sqrt P/o$, $f=f_*/o$, $u=2\sqrt{1-z}$ und $J_o$ die durch $o$ geteilte gemeinsame Norm der beiden spurlosen Beiträge von $B,F$. §6 gibt
$$
0\le x\le\sqrt{r(1-r)},\quad 0\le f\le1-r,\quad
J_o^2\le3/4-r(1-r)-2x^2+
\left(\sqrt{5/6}\,r+\sqrt{3/2}\sqrt{(1-r)^2-f^2}\right)^2.
$$
Bei $o=0$ setzt man $x=f=J_o=0$. Alle Radikale bezeichnen nichtnegative Wurzeln.

Die drei entscheidenden Ungleichungen sind für jedes $A_*>0$
$$
m\le A_*a+e/A_*+nsq+oux,\quad
y\le nwl+of,\quad t\le nT_e+oJ_o .
$$
Die erste folgt aus der Projektion auf $H$ und $2\sqrt{ae}\le A_*a+e/A_*$. Die zweite ist die Dreiecksungleichung für den Block vom Grad zwei. Die dritte ist die Dreiecksungleichung im direkten Summenraum der beiden spurlosen Diagonalblöcke. Der Block vom Grad drei ist an keiner Stelle auf null gesetzt. Das erlaubt den stärkeren Schluss über $W-v^2$.

## 8. Das rationale Zertifikat für $1/50\le\delta\le23/75$

Nehmen wir $W_0\ge31/27$ an. Da $2y^2\le(4/3+\delta)^2/4$, gilt $m>0$ und $0\le\theta=y/m\le33/50$. Wir verwenden die Variablen in Closure.lean. Für jedes Tupel $(\theta,z,\delta,s)$ werden ein Winkelgewicht $\lambda\ge0$, ein Gewicht $\rho>0$, ein Parameter $\sigma$, eine Schranke $K_*$ und $A_*>0$ gewählt. Das Zertifikat verifiziert, mit gemeinsamer Reserve $\epsilon=10^{-6}$,
$$
\begin{aligned}
 K_*&\le m+\lambda y,\qquad A_*+\sigma(4/3+\delta)\le K_*+\rho t,\\
 sq+\lambda wl+\rho T_e+(1-s)/A_*+\epsilon
 &\le A_*+(4-2s)\sigma,\\
 ux+\lambda f+\rho J_o+\epsilon &\le A_*+(3-2r)\sigma .
\end{aligned}
$$
Multipliziert man die beiden letzten Zeilen mit $n,o$ und addiert $A_*a$, so ist die rechte Seite genau $A_*+\sigma(2c+4e+b+3d)=A_*+\sigma(4/3+\delta)$. Nach §7 entsteht der Widerspruch $\epsilon(n+o)\le0$, denn $a=1$ würde $L=4$ bedeuten.

### 8.1 Intervallabdeckung und Endpunkte

[cover.txt](../checks/zero/cover.txt) ist ein binärer Baum. Er startet mit $[0,33/50]\times[0,1/3]\times[1/50,23/75]$ in der Reihenfolge $\theta,z,\delta$. L, Z und D halbieren das entsprechende Intervall, zuerst wird die untere Hälfte gelesen. Jedes Y-Blatt enthält eine lückenlose Zerlegung von $[0,1]$ in $s$. Der Prüfer fordert exakt anschließende rationale Endpunkte und vollständigen Verbrauch der Eingabe. In jeder Zeile stehen $\rho,\sigma$, die feste Moduszahl 0, eine Tangentensteigung $j_*>0$, je vier Multiplikatoren für beide Endpunkte und die Endpunkte selbst. Der Suchcode cover.cpp schlägt nur Werte vor.

Auf dem Winkelintervall $[i,j]$ wähle $\lambda=(i+j)/2$. $K_*$ ist die kleinere der beiden abgerundeten Wurzeln aus $(31/27)(1+\lambda h)^2/(1+h^2)$ an den Endpunkten. Die Differenz $(31/27)(1+\lambda h)^2-K_*^2(1+h^2)$ ist konkav, wie die zusätzliche Vorzeichenprüfung sicherstellt. Damit folgt die erste Winkelabschätzung. Als $A_*$ dient das Minimum von $K_*+\rho\sqrt{8\delta/9-5\delta^2/12}-\sigma(4/3+\delta)$ an den beiden Endpunkten des Defektintervalls mit jeweils abgerundeter Wurzel. Konkavität rechtfertigt diese Wahl. Für die gerade Gruppe wird $K(z)$ am oberen Ende nach oben abgeschätzt, für die ungerade Gruppe $u$ am unteren Ende nach oben. Diese beiden Ersetzungen vergrößern die zulässigen Beiträge.

### 8.2 Gemeinsame Rechenregel

Falls $O^2+P X^2+QY^2\le M_*$, $0\le X\le H_*$, $0\le Y\le J_*$, $P,Q\ge0$ und $C_*>0$, dann gilt für beliebige $x_0,y_0$
$$
b_* X+c_*Y+\rho O
\le C_*(M_*+P x_0^2+Q y_0^2)+\rho^2/(4C_*)
 +(b_*-2C_*P x_0)_+H_*+(c_*-2C_*Qy_0)_+J_*.
$$
Hier ist $(d)_+=\max(d,0)$. Dies sind drei quadratische Ergänzungen, formalisiert als VZero.ellipsoid in Dual.lean.

### 8.3 Gerade Gruppe

Ersetze $w$ durch $s j_*+(1-s)/j_*$. Dies ist eine obere Schranke für $2\sqrt{s(1-s)}$. Bei festem $q,l,G$ ist die Wurzel der oberen Grenze für $T_e^2$ konvex in $s$. Der erste Vektoreintrag ist nichtnegativ und linear, der zweite nichtnegativ und konvex. Die Norm ist auf diesem Quadranten koordinatenweise monoton. Daher genügen beide Endpunkte für $s$, auch bei verschiedenen Hilfsmultiplikatoren an den Endpunkten.

Sei $K_2$ die nach oben gerundete Grenze für $K(z)^2$. Mit $0<\eta<1$, $U=(2s-1)^2/\eta$, $B=4(1-s)^2/(1-\eta)$ ergibt gewichtetes Cauchy–Schwarz
$$
T_e^2+(s^2/K_2+U)q^2+B l^2
\le s^2+4U/3+B.
$$
Wende §8.2 an mit $X=q,Y=l,H_*=\sqrt{K_2},J_*=1,b_*=s,c_*=\lambda(s j_*+(1-s)/j_*)$. Die vier gespeicherten Hilfswerte sind $\eta,C_*,x_0,y_0$.

### 8.4 Ungerade Gruppe

Der Prüfer teilt $r$ in 32 gleich lange Intervalle. Für jedes wählt er $p_*>0$ und $C_*>0,x_0,y_0$. Die Vorschläge werden anschließend als rationale Zahlen behandelt. Setze $G_*=3/2+5/(4p_*)$. Die gemischte Wurzel im Quadrat für $J_o$ wird durch $p_*r^2+5((1-r)^2-f^2)/(4p_*)$ abgeschätzt. Das liefert
$$
J_o^2+2x^2+G_* f^2\le3/4-r(1-r)+(5/6+p_*)r^2+G_*(1-r)^2.
$$
Die rechte Seite ist konvex. Für den Mittelpunkt $r_0$ majorisiert
$$
H_*=\frac{r_0(1-r)+(1-r_0)r}{2\sqrt{r_0(1-r_0)}}
$$
die Wurzel $\sqrt{r(1-r)}$. Das folgt durch Quadrieren oder aus dem arithmetisch-geometrischen Mittel. Den Nenner rundet der Prüfer nach unten. Verwende §8.2 mit $X=x,Y=f,J_*=1-r,b_*=u,c_*=\lambda$. Der resultierende Ausdruck ist konvex in $r$. Deshalb genügen seine Werte an den Endpunkten.

### 8.5 Prüfstand

[certificate.py](../checks/zero/certificate.py) prüft 42 Blätter, 258 Teilbereiche, 516 gerade und 16 512 ungerade Endpunktabschätzungen. Sämtliche Ungleichungen werden als Brüche geprüft. Die Rundungsrichtung jeder Wurzel wird durch zwei ganzzahlige Quadrattests abgesichert. Dezimalangaben und die Vorschläge der Suche gehen nur als rationale Hilfswerte ein. Die kleinsten nach unten abgesicherten Reserven sind größer als $0.0000642894$ beziehungsweise $0.0000613105$. Damit bleibt mehr als die verwendete Reserve. Das [Protokoll](../logs/calculations.txt) gehört zum Zertifikat.

Das schließt den analytischen Beweis mit rationaler Fallprüfung. Zusammen mit §§3–5 gilt die Behauptung in §1. Der endliche Nachweis für Cover läuft außerhalb des Lean-Kernels. Die vollständige Identifikation des Feldraums mit Split, Mixture und den Achsenbedingungen ist ebenfalls analytisch. Eine unabhängige Durchsicht dieser Übergänge ist besonders wichtig.

## 9. Angriffe auf den Beweis

**Ein echter Zustand widerlegt eine Abkürzung.** Setze $\xi=(12-2\sqrt{13})/69$ und $\zeta=(1-5\xi)/3$. Die Ziffer 0 bezeichnet hier Achse 10.
$$
X=\sqrt{\xi}(e_{1235}+e_{1267}+e_{3480}+e_{6789}-e_{3589})
+\sqrt\zeta(e_{1248}+e_{1346}+e_{2347}).
$$
Keine zwei Monome teilen drei Indizes. Die ersten vier Besetzungen sind von den übrigen durch eine Lücke größer als 0.14 getrennt. Es gilt $S=(92\xi^2-32\xi+8)/3=56/27$. Die Terme aus $BE$ und $CF$ löschen sich auf $e_{12356789}$ aus. Es bleiben $v=0$, $b+d=1-3\xi\approx0.791787$ und $W=4\xi^2$. Der Zustand widerlegt $v=0\Rightarrow b+d=0$. Er liegt weit unter dem Ziel. Siehe [cancellation.py](../checks/zero/cancellation.py) und [Witness.lean](../lean/Witness.lean).

**Ein Skalarbeispiel widerlegt getrennte Abschätzungen.** Bei $\delta=0.2$, $(c,b,d)=(0.33,0.108,0.075)$, $z=0.06$, $H_0=0.12$, $g=0.04$, $m=0.965$, $y=0.487$ ist $W_0=584197/500000>31/27$. [challenge.py](../checks/zero/challenge.py) benennt und prüft exakt die bestandenen Einzelbedingungen. Die erforderlichen Beiträge von $BF$ und $F^2$ erzwingen über §6 jedoch $t<0.31$, während die tatsächliche Streuung $t>0.40$ verlangt. Es gibt keinen zugehörigen Feldzeugen.

**Offene Frage.** Ein Zustand mit $p_2\ge91/972$ muss $v^2\ge2/27$ erfüllen. Für das volle Problem muss man den Beitrag $2BE+2CF$ gemeinsam mit den bereits ausgenutzten Projektionen kontrollieren. Weder die Reduktion auf fünf Paare noch ein Ausschluss aller Zustände mit $v>0$ folgt hieraus.

## 10. Was bei Gleichheit erzwungen wird

Bei $W_0=31/27$ gehört der Zustand wegen §8 zum kleinen Bereich. Die letzte Abschätzung aus §5 erzwingt $\delta=b=d=0$ und $c=1/3$. Damit sind $a=1/2$ und $e=1/6$. Bereits die erste Schranke
$$
W_0\le (2\sqrt{ae}+\|C^2\|)^2+4\|CE\|^2\le (2\sqrt{ae}+2c/\sqrt3)^2+4ce=31/27
$$
muss in beiden Schritten Gleichheit haben. Insbesondere liegen wegen $g=0$ alle Zeilen von $C$ in der Richtung $D_E$. Schreibe $C=\alpha\omega$ mit $\|\omega\|=1$ und $\omega=D_E/\sqrt e$. Somit
$$
\|\alpha^2\|\,\|\omega^2\|=2c/\sqrt3.
$$
Die beiden Faktoren sind durch $c$ und $2/\sqrt3$ begrenzt. In der Schiefnormalform einer normierten Zweiform mit Paaramplituden $s_i$ ist das Normquadrat des äußeren Quadrats $2(1-\sum_i s_i^4)$. Deshalb sind beide inneren und alle drei äußeren Paaramplituden jeweils gleich groß. Die Formen $A,C,E$ haben in diesen Basen jeweils nur eine gemeinsame Phase pro Block, weil $E$ proportional zum Hodge-Dual von $\omega$ ist. Gleichheit im Dreieck für $2AE+C^2$ besagt $\phi_A+\phi_E=2\phi_C$ modulo $2\pi$. Die Phasen lassen sich durch je eine skalare unitäre Transformation im inneren und äußeren Raum entfernen. Für die halben Phasen kann eine Vorzeichenwahl nötig sein, um das Vorzeichen von $C$ anzupassen.

Es bleibt genau der Zeuge aus §1 bis auf unitäre Orbitaltransformation. Dies klassifiziert die Gleichheit von $W_0$ im komplexen Raum. Auch reelle Gleichheitszustände liegen in dieser unitären Bahn. Eine Zerlegung der reellen Menge in orthogonale Bahnen wird hier nicht behauptet. Equality.lean prüft die skalare Notwendigkeit der Massen unter den genannten Eingaben. Die anschließende Orbitrechnung ist analytisch.
