# Die Polarform, der führende Eigenraum und Kandidat 7

Christof Krieg · MAAT · 22. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind.

## 1. Was ausgeschlossen wird

Wir betrachten normierte reelle oder komplexe Vierformen in zehn Orbitalen bei $p_1=7/54$. Für $W=\|X\wedge X\|^2$ gilt $972p_2=58+27W$. Der [bisherige analytische Bereich](bessel.md) lautet $89\le\max 972p_2<91.5475$ unter den dort dokumentierten Voraussetzungen.

Zerlege $X=A+B+C+F+E$ nach dem Grad $4,3,2,1,0$ in den vier inneren Richtungen. Die Normquadrate sind $a,b,c,d,e$. Produkte sind äußere Produkte mit orthonormalen geordneten Monomen. Setze
$$
m=\|2AE+C^2+2BF\|,\qquad v=\|2BE+2CF\|,\qquad y=\|2CE+F^2\|.
$$
Dann $W=m^2+v^2+y^2$. Sei $H$ die äußere Einheitsvierform in Richtung des ersten Ausgangs nach Abspaltung des inneren Volumens, $U=|\langle H,E\rangle|^2$, $R=e-U$ und $h=b-\|BH\|^2$. Für $v>0$ sei $J=\star(2BE+2CF)/v$ mit antilinearem Hodge-Stern. Bei $v=0$ ist die gewünschte obere Schranke für $v$ trivial. Schreibe
$$
j=\|JF\|^2,\quad f=\|F^2\|,\quad \eta=\|CE\|,\quad Z=2|[JCF]_{\rm vol}|,\quad \Lambda=\lambda_1^2+\lambda_2^2
$$
für die beiden größten Singularwerte von $J$. Wir unterscheiden drei Aussagen.

* **Clouds Ausschluss** gilt für die festen Quotienten $j/d=5937/4585$, $f/d=528/917$ von 6B. Das Intervall für die größere Paarstärke ist leer.
* **Neuer Ausschluss.** Für $(a,b,c,d,e)=(.309,.212,.254,.14,.085)$, $U=.079$, $h=.171$ und $m\ge.886$ folgt $v<.57553$. Dabei sind $j,f,\Lambda,\eta,y$ frei. Bei $m=.886$ und $y=.32$ folgt sogar $58+27W<90.904$. Dies ist eine Aussage über diesen Ausschnitt.
* **Gegenprobe.** Der neue skalare Zeuge in §6 ändert weitere Daten. Er zeigt, welche Grenze das dokumentierte System notwendiger Bedingungen hat. Seine Realisierbarkeit als Zustand ist offen.

## 2. Die komplexe Polarform

Bei $f>0$ sei $D=F^2/f$ nach Abspaltung des äußeren Volumens. Wähle eine unitäre Schiefnormalbasis mit $D=s e_{12}+t e_{34}$, $s\ge t\ge0$, $s^2+t^2=1$. Die [Existenz der beiden Ebenen](../lean/Frame.lean) folgt aus der Schiefsymmetrie der komplexen bilinearen Paarung. Phasen der beiden Koeffizienten lassen sich durch Basisphasen fixieren. In dieser Basis sei $\Omega=e_{12}+e_{34}$. Dann
$$
\|\Omega\|^2=2,\qquad \|\operatorname{Mat}(\Omega)\|_{\rm op}=1,\qquad
 |\langle\Omega,F^2\rangle|=f(s+t).
$$
Bei $t=0$ darf das zweite Paar beliebig unitär ergänzt werden. Bei $f=0$ genügt die alte Schranke mit verschwindendem Paarterm und man normiert $F^2$ nicht. Der Gewinn gegenüber $f/s$ ist $ft(s-t)/s$. Er verschwindet sowohl bei $t=0$ als auch bei $s=t$.

Die Form ist im Skalarprodukt an erster Stelle konjugiert. Für komplexe Spalten ist die Auswertung $x^T\overline{\operatorname{Mat}(\Omega)}y$ bilinear. In Normalform ist sie das hermitesche Skalarprodukt von $\bar x$ mit $(y_2,-y_1,y_4,-y_3)$. Somit ist ihr Betrag höchstens $\|x\|\|y\|$. Eine gemeinsame unitäre Koordinatentransformation beider Spalten erhält die Schranke. Die SVD-Basis von $J$ braucht dazu nicht die Normalbasis von $D$ zu sein. Äußere Volumenphasen multiplizieren die Gesamtsumme mit einer Zahl vom Betrag eins.

**Kontrolle ohne Wahl einer Normalbasis.** In vier inneren Dimensionen schreibe $P=[D^2]_{\rm vol}$ und $\xi=P/|P|$ für $P\ne0$, sonst $\xi=1$. Dann liefert
$$
\Omega=\frac{D+\xi\star_4D}{\sqrt{1+|P|}}
$$
eine solche Testform. In Normalform ist $|P|=2st$. Bei einem Basiswechsel kompensiert $\xi$ die Volumenphase des antilinearen Sterns. [stress.py](../checks/polar/stress.py) verwendet diese Formel. Clouds Prüfer extrahiert die Polarform mit einer Matrix-SVD.

### Anschluss an VB.Pieces

Zerlege wie in [der Spaltenrechnung](columns.md) nach der Zahl der äußeren Zusatzachsen in $F_0,F_1,F_2$. Nur $2F_0F_2+F_1^2$ trägt zu $F^2$ bei. Nimm die vier komplementären äußeren Spaltenpaare $X_i,Y_i$ der Sektoren 0 und 2 sowie die sechs Paare $A_i,B_i$ im mittleren Sektor mit den Sortiervorzeichen in der ersten Spalte. Die Buchstaben sind hier lokale Spaltenvariablen. Schreibe $T(U,V)=\sum_i\langle\Omega,U_i\wedge V_i\rangle$. Das gleiche $\Omega$ gilt in beiden Summen. Daher
$$
f(s+t)=|2T(X,Y)+2T(A,B)|\le 2\|F_0\|\|F_2\|+\mathrm{cross},\qquad \mathrm{cross}=2|T(A,B)|.
$$
Für die mittleren Spalten nehme man nach Anwesenheit der vierten aktiven Außenachse die Massen $H_1$ und $P_1+Q_1-H_1$. Hier ist $P_1$ die Masse der Dreiergruppen mit blockierter vierter Achse. Damit $H_1\ge P_1$. Es folgt
$$
\mathrm{cross}^2\le4H_1(P_1+Q_1-H_1)\le(P_1+Q_1)^2 .
$$
Falls $P_1\ge Q_1$, ist die rechte Produktgrenze höchstens $4P_1Q_1$, da $(H_1-P_1)(H_1-Q_1)\ge0$. Alle reinen $j$- und Massendaten bleiben unverändert. [PolarBridge.lean](../lean/PolarBridge.lean) rekonstruiert aus den ursprünglichen Sektordaten und den Spalten die geänderten Felder von [VB.Pieces](../lean/Envelope.lean). [Orientation.lean](../lean/Orientation.lean) leitet die Auswertung aus der vektoriellen Spaltengleichung einschließlich gemeinsamer Phase ab und verbindet sie mit Clouds Satz.

## 3. Wo die Übertragung scheitert

Clouds Warnung vor der Konstante 1.4995 ist berechtigt. Im Beweis mit einer normierten Zweiform war die Spur der quadrierten Testmatrix 2. Bei der vollen Polarform ist sie 4. Tatsächlich ist die Übertragung der kleineren Konstante **falsch**.

Wähle $\lambda=(2,2,1,1)/\sqrt{10}$, $F_1=0$ und nutze die Vorzeichenkonvention von [VColumns21, §2](columns.md). Die Matrix $X$ habe $X_{12}=-X_{21}=a'$, $X_{34}=-X_{43}=b'$ und sonst null, $Y=\operatorname{diag}(c',c',d',d')$. Teile beide durch $\sqrt{2n}$ mit $n=a'^2+b'^2+c'^2+d'^2$. Damit ist $\|F\|^2=1$. Für nichtnegative Parameter gilt
$$
j=\frac{.8a'^2+.2b'^2+c'^2+d'^2+.8c'd'}{n},
 \quad F^2=\frac{2a'c'e_{12}+2b'd'e_{34}}{n}
$$
mit unterdrücktem äußerem Volumen. Setze $(a',b',c',d')=(2,1,4,4)$. Somit
$$
j=\frac{241}{185},\quad f=\frac{8\sqrt5}{37},\quad f(s+t)=\frac{24}{37},\qquad
 \boxed{j+.35 f(s+t)=\frac{283}{185}>1.4995.}
$$
Der Wert liegt unter 1.561. Die alte Schranke für $j+.35f$ bleibt gültig. [Polar.distinct](../lean/Orientation.lean) prüft den rationalen Vergleich ab der Parameterformel. Der direkte Test in 210 Koordinaten steht in [stress.py](../checks/polar/stress.py).

## 4. Der enge Ausschluss von 6B

Bei $\Lambda=.8$ gilt $1+\sqrt{\Lambda(1-\Lambda)}=1.4$. [VB.support](../lean/Envelope.lean) mit $\ell=.35$ und $M=1.561$ liefert
$$
j+.35f(s+t)\le1.561d.
$$
Mit den festgelegten beiden Quotienten folgt $s+t\le244037/184800=C_0$. Da $s\ge1/\sqrt2>C_0/2$, liefert $s^2+(C_0-s)^2\ge1$ die untere Grenze $s\ge(C_0+\sqrt{2-C_0^2})/2>.9133$.

Setze $G=\star(JF)$ und $r_D=\|\Pi_DG\|^2/d$ für die Projektion auf die innere **Einheitsrichtung** $D$ bei freier äußerer Zweiform. Die [Zeilenabschätzung](columns.md) mit der relativen Masse $\omega$ in den ersten beiden inneren Zeilen gibt
$$
r_D\le t^2\omega+s^2(1-\omega),\qquad \omega\ge (f/d)s .
$$
Einsetzen und Maximieren am linken Rand liefert $r_D<.482714$. Erforderlich wäre $r_D>.4838041$. Mit $y=2\eta+f$ ist $CE$ positiv parallel zu $F^2$. Bei Gewicht .8185 folgt $Z<.410592$, zusammen mit Bessel sogar $v<.579973$. [Polar6.lean](../lean/Polar6.lean) kompiliert unverändert. [Die unabhängige Rechnung](../checks/polar/rational.py) nutzt rationale Wurzelintervalle und erhält bereits $v<.579970$ bei denselben Daten.

## 5. Freie Größen über die Projektion auf den führenden Eigenraum

Dieser zweite Beweis nutzt den [Spektralansatz aus VPositive21, §3.1](positive.md) mit zwei Ergänzungen. Wir behalten die Norm des Rieszvektors zum **selben** Test $J$ und nutzen die kleinste Paarstärke der führenden äußeren Zweiform. Dieser Abschnitt erfordert keine Normierung von $F^2$.

### 5.1 Ein großer Beitrag aus C²

Setze $q=|\langle H,C^2\rangle|/c$ nach Abspaltung der inneren Volumenform. Dann gilt
$$
m\le P+Q+cq,\qquad P^2\le4aU,\qquad Q^2\le4dh.
$$
Die angegebenen Daten mit $m\ge.886$ erzwingen $q\ge1.0396$. Wähle die Phase von $C/\sqrt c$ so, dass die zugehörige reelle quadratische Form den Wert $q$ hat. Kompensiere die Phase bei der Auswertung des linearen Funktionals. Für die reelle Theorie genügt die komplexe Abschätzung durch Einbettung.

In den drei Paaren der äußeren Normalform von $\star_6 H$ hat die symmetrische Paarung die Matrix
$$
M=\begin{pmatrix}0&c_3&c_2\\c_3&0&c_1\\c_2&c_1&0\end{pmatrix},\qquad
 \sum_i c_i^2=1,\quad c_i\ge0 .
$$
Ihre Eigenwerte sind $k,-\tau,-(k-\tau)$ mit $k\ge\tau\ge k/2$. Es gilt $k^2-k\tau+\tau^2=1$ und $k+\tau\le2$. Die restlichen gemischten äußeren Paare haben Beträge höchstens $\max c_i\le\tau$ durch die Zweierhauptblöcke. Für $q>1$ ist $k>1$ und die führende äußere Richtung $\psi=(u_1,u_2,u_3)$ einfach. Die reelle innere Paarung darf man in einer unitären Basis als Realteil der Summe komplexer Quadrate schreiben. Die Masse $S$ des normierten $C$ im **positiven reellen** führenden Eigenraum erfüllt daher
$$
q\le kS+\tau(1-S),\quad S\ge1/2,\quad 3q^2\le4(1-S+S^2).
$$
Die letzte Ungleichung folgt durch quadratische Ergänzung mit der Gleichung für $k,\tau$. Damit $S\ge.746$.

### 5.2 Ein kleinerer Projektionsfaktor

Sei $z=\min_i u_i^2$, nach Umsortierung $z=u_3^2$. Aus dem Rayleigh-Quotienten und Cauchy folgt
$$
k^2=4(c_1u_2u_3+c_2u_1u_3+c_3u_1u_2)^2
 \le 4(u_1^2u_2^2+u_1^2u_3^2+u_2^2u_3^2)\le1+2z-3z^2.
$$
Jeder Einheitsvektor des reellen führenden Raums hat bis auf eine gemeinsame Phase die Gestalt $\xi\otimes\psi$ mit $\|\xi^2\|=1$. Denn die inneren Koordinaten in der Basis der Einheits-Paarung sind reell. Aus $2s_\xi t_\xi=1=s_\xi^2+t_\xi^2$ folgen zwei gleiche Paarstärken. Die innere Multiplikation mit $\xi$ hat deshalb Operatornorm $1/\sqrt2$. Dieser Schritt wäre auf der gesamten komplexen Hülle falsch.

Die äußere Multiplikation einer Dreiform mit $\psi$ hat Norm höchstens $\sqrt{1-z}$. Testet man das Ergebnis gegen eine komplementäre Einheits-Einsform $\alpha$, genügt Cauchy mit $\|\alpha\psi\|^2=\sum_i(1-u_i^2)\|\alpha_i\|^2\le1-z$, wobei $\alpha_i$ die Anteile in den drei Paaren sind. Für das Tensorprodukt multiplizieren sich die Operatornormen.

Seien $x,y'$ die Normen der beiden orthogonalen Anteile des reellen Rieszvektors für $C'\mapsto\operatorname{Re}[JC'F]_{\rm vol}/\sqrt d$ mit passend gewählter Phase, zuerst im positiven führenden Raum, dann im Komplement. Es gilt
$$
x^2\le(1-z)/2,\qquad x^2+y'^2\le j/d,\qquad
 Z\le2\sqrt{cd}\,(\sqrt S\,x+\sqrt{1-S}\,y').
$$
Die erste Aussage folgt durch Testen mit dem normierten projizierten Rieszvektor. Die zweite folgt durch den antilinearen Hodge-Stern und die reelle Orthogonalzerlegung.

Aus $k-1\le z\le1-2x^2$ und $k+\tau\le2$ folgt
$$
.0396\le q-1\le (1-2x^2)(2S-1).
$$
Mit $B=2S-1>0$ gilt $.0396/B\ge.1584(1-B)$ wegen $(B-1/2)^2\ge0$. Also
$$
x^2\le.5-.0792+.0792(2S-1).
$$

### 5.3 Derselbe Test für die beiden Beiträge zu v

Young mit Gewichten .24 und .096 auf den beiden Projektionen gibt
$$
Z\le.096\,j/d+.144x^2+.03556\left(S/.24+(1-S)/.096\right).
$$
Nach Einsetzen der vorigen Geraden ist der Koeffizient von $S$ negativ. Bei $S=.746$ ergibt sich
$$
Z\le.096\,j/d+.144\cdot.4597664+.03556(.746/.24+.254/.096).
$$
Für denselben Test $J$ gelten die [beiden Zeilengruppen](../lean/SameTest.lean) mit $j/d\le1+\rho$, $\rho^2\le\Lambda(1-\Lambda)$. Der [Bessel-Schritt](bessel.md) liefert $v\le X_0+Y_0+Z$ mit
$$
X_0^2\le4\cdot.079\,b_0,\quad Y_0^2\le4\cdot.006\,w_0,\quad b_0\le.041,\quad b_0+w_0\le.212\Lambda.
$$
Damit $X_0+Y_0\le(1.388-.231)\cdot.041+.079/1.388+.006/.231+.231\cdot.212\Lambda$. Auf dem Kreis $\rho^2+(\Lambda-.5)^2\le.25$ ist $.231\cdot.212(\Lambda-.5)+.096\rho\le.053885$. Summieren ergibt
$$
\boxed{v<.57553,\qquad 58+27(.886^2+v^2+.32^2)<90.904.}
$$
[TopSpace.lean](../lean/TopSpace.lean) und [Release.lean](../lean/Release.lean) prüfen die algebraischen Folgerungen. Der Übergang vom vollständigen Feld zur reellen Spektralzerlegung und den gemeinsamen Normdaten bleibt ein analytischer Beweisschritt. Die zweite Zahl gilt für $m=.886,y=.32$. Sie ist keine globale Obergrenze.

## 6. Kandidat 7

**Status.** Der Zeuge erfüllt die in [Seventh.lean](../lean/Seventh.lean) spezifizierten notwendigen Bedingungen. Er belegt die Lücke in dieser skalaren Beschreibung. Bisher liegt keine gemeinsame Vierform mit diesen Daten vor. Die Auswahl der Zahlen erfolgte explorativ. Die abschließenden Prüfungen sind rational.

Das Spektrum ist wie zuvor
$$
(.726,.726,.534+\delta,.534-\delta,.505,.251,.181,.181,.181,.181),\quad
 \delta=\sqrt{7291/27000000}.
$$
Es hat Summe 4, Quadratsumme $56/27$, obere Vierersumme 2.52 und $I=100991/2700000$. Der Achsentest wird für das neue $W$ erneut ausgeführt.

| Größe | Wert |
|---|---|
| $a,b,c,d,e$ | .32865, .1794, .27045, .1263, .0952 |
| $U,R,h$ | .089, .0062, .15227 |
| $m,v,y$ | .8896, .5617, .34 |
| $q,g,P,Q$ | .9997, 1.109, .34204, .27730 |
| $X_0,Y_0,Z$ | .09825, .0537, .40975 |
| $j/d,f/d,\Lambda,\rho$ | 1.28, .609, .8, .4 |
| $f,\eta$ | .0769167, .13885 |
| $s,t,\omega,r_D$ | $1200/1201$, $49/1201$, .61, .318 |
| ältere Nebenvariablen $z,k,u_B,x_C$ | .067, 1.1038, .07882, .1146 |
| alte Zeilenvariable $r$ | .06 |

Die älteren Nebenvariablen in der Tabelle gehören zur [vorherigen Relaxation](../lean/Sixth.lean). Insbesondere ist das dortige $z$ die kleinste quadratische Paarstärke von $\star H$. Es ist nicht die kleinste quadratische Paarstärke des Eigenvektors aus §5. Die beiden Bezeichnungen für $k$ haben ebenfalls verschiedene Rollen, die ältere ist ein Hilfswert für die Obergrenze.

Die neue Mindestforderung $q>1$ aus den Daten von 6B entfällt. Die Massen und $h$ haben sich geändert. Die Aussage in §5 mit ihren festen Daten gilt daher nicht für 7. Die früher nur abgeschätzte parallele Komponente ist durch die Normidentität festgelegt,
$$
u=\operatorname{Re}\langle D,CE\rangle=\frac{y^2-4\eta^2-f^2}{4f}\simeq .105850001564<\eta .
$$
Die komplette gerichtete Familie $Z^2\le4(j+pdr_D)(c-pu^2/((1+p)e))$ für $p\ge0$ wird nach Multiplikation mit $1+p$ als quadratische Ungleichung geprüft. Dasselbe gilt für die frühere Familie mit $\eta$ bei $0\le p\le1$. Für die Stützfamilie von VB.Allows genügt der Rayleigh-Quotient am Vektor $(2,5)$. Sein konstanter Teil $(4\cdot.8+25\cdot1.4)/29$ übertrifft $1.28$, seine Steigung $20/29$ übertrifft $.609(s+t)$. Das umfasst alle nichtnegativen Steigungen und auch die ältere Stütze mit $f/s$. Weiter ist $1.28+.35\cdot.609=1.49315<1.4995$.

Es folgt im skalaren System
$$
W=1.22249505,\qquad 58+27W=91.00736635>91 .
$$
Die Prüfung bezieht sich auf Axes und Polar.Extended einschließlich Extra. Sie fordert weder gemeinsame Matrizen für alle Tests noch eine vollständige Lösung der Stationaritätsgleichungen.

## 7. Welche Teildaten sind tatsächlich realisierbar?

Normiere nur für den Test von $J,F$ auf $d=1$. Die reelle Familie aus §3 realisiert gleichzeitig $\Lambda=.8$, $f=.609$, $s=1200/1201$, $t=49/1201$ und $j=1.28$. Setze $n=1$ und $P\in[.68,.69]$. Wähle die positiven Quadratwurzeln für
$$
\begin{aligned}
 a'^2&=(P-\sqrt{P^2-f^2s^2})/2,& c'^2&=P-a'^2,\\
 b'^2&=(1-P-\sqrt{(1-P)^2-f^2t^2})/2,& d'^2&=1-P-b'^2 .
 \end{aligned}
$$
Damit $2a'c'=fs$ und $2b'd'=ft$. Alle Radikanden bleiben positiv. [Die rationalen Wurzelintervalle](../checks/polar/rational.py) liefern $j(.68)<1.279084$ und $j(.69)>1.280242$. Stetigkeit genügt für den Zwischenwert.

**Diese Familie scheitert an der gemeinsamen Projektion.** Ihre inneren Massenanteile sind $P$ bei $F$ und $\Lambda=.8$ bei $J$ in der Normalbasis von $D$. Durch die Hodge-Vertauschung der beiden Paare und Cauchy folgt
$$
r_D\le\big(t\sqrt{.8P}+s\sqrt{.2(1-P)}\big)^2
 \le .8t^2+.2s^2<.201.
$$
Zurück bei den unnormierten Daten fordert allein das Gewicht $p=.523$ dagegen
$$
r_D\ge\frac{Z^2/(4d(c-pu^2/((1+p)e)))-j/d}{p}>.3149374 .
$$
Diese Trennung lässt sich für allgemeine Basen direkt nutzen. Sei $\lambda$ jetzt der Anteil der ersten beiden inneren Zeilen von $J$ in der Normalbasis von $D$. Die obige Schranke ist allgemein höchstens $t^2\lambda+s^2(1-\lambda)$. Für eine schärfere Einschränkung nutze $\omega\ge.609s$ und $1-\omega\le1-.609s$. Dann
$$
\sqrt{r_D}\le t\sqrt{\lambda\omega}+s\sqrt{(1-\lambda)(1-\omega)}
 \le t+s\sqrt{(1-\lambda)(1-.609s)} .
$$
Bereits $\lambda\ge.32$ ist unmöglich. Die beiden größten inneren Richtungen von $J$ dürfen sich also nur schwach mit dem führenden Paar von $D$ überschneiden, gemessen an dieser Zeilenmasse. Offen bleibt, welche stärkere Einschränkung sich direkt aus der gemeinsamen Orientierung ableiten lässt.

**Offene Frage.** Können allgemeine reelle oder komplexe Formen bei diesen $j,f,s,t,\Lambda$ den Projektionswert oberhalb .3149374 erreichen? Die vier Parameter aus §3 testen nur eine spezielle Orientierung. Ein Ausschluss muss auch andere relative Basen und alle mittleren Sektoren erfassen.

### Engeres notwendiges Fenster für die allgemeine Orientierung

Da $JJ^\dagger$ Spur eins und obere Zweiersumme .8 hat, liegt die Spur auf jeder inneren Zweiebene zwischen .2 und .8. Direkt in der Eigenbasis ist sie eine Summe der vier Eigenwerte mit Gewichten in $[0,1]$ und Gewichtssumme zwei. Ferner $\omega\ge.609s$. Für $A,B>0$ gilt
$$
2\sqrt{r_D}\le
 t(A\lambda+\omega/A)+s\big(B(1-\lambda)+(1-\omega)/B\big).
$$
Bei beiden folgenden rationalen Wahlen ist die rechte Seite fallend in beiden Variablen. Für $(A,B)=(1.598,.717)$ widersprechen $\lambda\ge.2383$ und $\omega\ge.609s$ dem erforderlichen $\sqrt{r_D}>.56119$. Für $(A,B)=(1.77,.684)$ gilt dasselbe bei $\lambda\ge.2$ und $\omega\ge.626$. Damit bleiben für die **angegebenen Paarstärken** von 7 die notwendigen Intervalle
$$
\boxed{.2\le\lambda<.2383,\qquad .609\cdot1200/1201\le\omega<.626 .}
$$
[Window7.lean](../lean/Window7.lean) prüft den erforderlichen Wert und die beiden Tangenten. Diese Intervalle können nicht ungeprüft auf geänderte Paarstärken übertragen werden.
