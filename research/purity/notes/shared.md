# Eine gemeinsame Testform für zwei gemischte Produkte

Christof Krieg · MAAT · 22. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind. Die Kandidatennummern und offenen Fragen beziehen sich auf den jeweiligen Rechenstand.

## 1. Was bewiesen werden soll

Wir verwenden eine reine normierte Vierform $X$ in zehn reellen oder komplexen Dimensionen. Die geordneten Determinantenmonome sind orthonormal. Die reduzierten Dichtematrizen haben Spur eins und $p_1=7/54$. Für $T=4\gamma_1$ und die absteigend geordneten Besetzungen $t_i$ gilt $\sum t_i=4$ und $\sum t_i^2=56/27$. Mit $W=\|X\wedge X\|^2$ gilt $972p_2=58+27W$. Der erste natürliche Viererraum ist der innere, die übrigen sechs Achsen sind der äußere Raum. Bei Gleichständen wählen wir eine geordnete Eigenbasis. Die Schlussfolgerungen gelten auch durch Komplexifizierung für reelle Daten.

Die Komponenten $A,B,C,F,E$ von $X$ haben die inneren Grade $4,3,2,1,0$ und Normquadrate $a,b,c,d,e$. Wir schreiben Produkte für äußere Produkte. Wie zuvor bezeichnen wir mit $L=4a+3b+2c+d$ die obere Viererbesetzung und setzen
$$
m=\|2AE+C^2+2BF\|,\quad v=\|2BE+2CF\|,\quad y=\|2CE+F^2\|,\quad W=m^2+v^2+y^2.
$$
Schreibe $f=\|F^2\|$, $\eta=\|CE\|$, $g^2=\|CF\|^2/(cd)$ und $s=\eta^2/(ce)$. Normierte Produkte werden nur bei positiven Nennern benutzt. Nullmassen behandelt man in den ungeteilten Formeln, indem alle Produkte mit dem Nullblock verschwinden.

**Ergebnis.** Unter den analytischen Voraussetzungen der Vorarbeiten ergibt sich
$$
\boxed{89\le\max 972p_2 < 91.561}.
$$
Die stärkere Produktschranke und die neue gemeinsame Testform sind für diese numerische Verbesserung entbehrlich. Sie schließen frühere skalare Beispiele aus. Die in §8 spezifizierte Relaxation lässt weiterhin den Wert $91.042492$ zu. Die Fragen nach $91$ und $89$ im gesamten Feldraum bleiben offen.

## 2. Die drei Sektoren für eine beliebige Testform

Für jede Einheitsform $J$ vom Grad $(1,1)$ liefert die Singulärwertzerlegung
$$
J=\sum_{i=1}^4\lambda_i e_i w_i,\qquad
 \lambda_i\ge0,\quad\sum_i\lambda_i^2=1.
$$
Dabei liegen die $e_i$ innen und die $w_i$ außen. Die äußeren Achsen $w_5,w_6$ ergänzen die aktiven vier. Bei Rangverlust werden Nullwerte und beliebige orthonormale Ergänzungen verwendet. Für eine komplexe Koeffizientenmatrix $M=U\Sigma V^\dagger$ verwendet man als äußere Basis die Spalten von $\bar V$, denn die Koeffizienten des Tensors transformieren bilinear. Man kann ebenso die Matrix als lineare Abbildung des inneren Dualraums in den äußeren Raum auffassen. [Singular.lean](../lean/Singular.lean) diagonalisiert $A^\dagger A$, normiert die nichtverschwindenden Bilder und ergänzt in Dimension sechs. Die zweiteilige Indexmenge enthält vier Paarplätze und zwei Zusatzachsen.

Zerlege $F=F_0+F_1+F_2$ nach der Anzahl der Zusatzachsen mit Massen $u,w,t$ und $d=u+w+t$. Multiplikation mit $J$ erhält diese Anzahl. Die drei Ausgänge sind orthogonal. Um innerhalb eines Sektors nichts doppelt zu zählen, fixiere die Zusatzachsen und die einzeln belegten Paarplätze einschließlich der belegten Seite. Ein Produkt mit $J$ ergänzt genau ein bisher leeres Paar. Das Muster der einfachen Plätze ist im Ausgang noch lesbar. Wegen des inneren Grades eins sind im Eingang null oder ein volles Paar möglich.

| Zusatzachsen | ohne volles Paar | Gruppen mit einem vollen Paar | freie Plätze je Gruppe | Gesamtzahl |
|---:|---:|---:|---:|---:|
| 0 | 4 | 6 | 2 | 16 |
| 1 | 24 | 8 | 3 | 48 |
| 2 | 12 | 1 | 4 | 16 |

Ohne volles Paar hat jeder Ausgang genau einen möglichen Eingang, daher ist der Faktor für das Normquadrat höchstens eins. Mit einem vollen Paar sei $n$ die Zahl der freien Plätze einschließlich des vollen Paars und $z_i$ der Koeffizient am Platz $i$. Da ganze Paare geraden Grad haben, können die Vorzeichen der festen Einzelachsen in den Eingangskoeffizienten absorbiert werden. Für die komplexen Koeffizienten genügt sogar die Dreiecksungleichung. Schreibe $l_i=|\lambda_i|$, $b_i=|z_i|$, $A_0=\sum l_i^2\le1$, $B_0=\sum b_i^2$. Der Überschuss des gewünschten Produkts über die Dreiecksabschätzung ist
$$
\begin{aligned}
 &(2-2/n)A_0B_0-\sum_{i<j}(l_i b_j+l_j b_i)^2\\
 &=(1-2/n)\sum_{i<j}(l_i b_j-l_j b_i)^2
    +(2/n)\sum_{i<j}(l_i b_i-l_j b_j)^2\ge0.
\end{aligned}
$$
Das ergibt exakt $1,4/3,3/2$. Addiert folgt
$$
j_F:=\|JF\|^2\le u+\tfrac43 w+\tfrac32t. \qquad\text{(1)}
$$
Scharfe Beispiele sind $J_n=\sum_{i=1}^n e_iw_i/\sqrt n$, $F=J_n w_{n+1}w_{n+2}$ für $n=2,3,4$. Dann ist $\|F\|=1$ und $\|JF\|^2=2-2/n$. Nullsingulärwerte sind zulässig.

[Factors.lean](../lean/Factors.lean) prüft die komplexen Ausgänge einzeln. [Sectors.lean](../lean/Sectors.lean) summiert die angegebenen Gruppengrößen mit beliebigen eingeschränkten Gewichten der Masse höchstens eins. Die Umordnung der ursprünglichen Monome in diese Gruppen ist das vorstehende kombinatorische Argument. Sie wird zusätzlich durch [stress.py](../checks/shared/stress.py) geprüft.

## 3. Komplementäre Paarung und neuer Defekt

Nur $F_0F_2$ und $F_1^2$ können die beiden Zusatzachsen genau einmal enthalten. Folglich $F^2=2F_0F_2+F_1^2$. Für die aktiven vier äußeren Achsen seien $\widehat w_i$ die komplementären Dreiformen mit Vorzeichen so gewählt, dass $-\widehat w_iw_i=w_1w_2w_3w_4$. Schreibe
$$
F_0=\sum_i x_i\widehat w_i,\qquad F_2=\sum_i y_i w_iw_5w_6
$$
mit inneren Einformen $x_i,y_i$. Das Minuszeichen kompensiert den Transport von $y_i$ an der Dreiform vorbei. Nach Abspaltung des äußeren Volumens ergibt sich genau $\sum_i x_i\wedge y_i$. Komplexe Bilinearität bleibt erhalten. Das hermitesche Skalarprodukt tritt in der Normrechnung auf,
$$
\|x_i\wedge y_i\|^2=\|x_i\|^2\|y_i\|^2-|\langle x_i,y_i\rangle|^2 .
$$
Daher
$$
\|F_0F_2\|\le\sum_i\|x_i\|\|y_i\|\le\sqrt{ut}.
$$
Ein weiterer Faktor $\sqrt2$ würde die Schätzung verschlechtern. Die sechs Koordinaten mit $i<j$ zählen jede innere Zweiform genau einmal. Eine über alle geordneten Paare summierte schiefe Matrix hätte das doppelte Normquadrat. Die Wahl $F_0=e_1w_1w_2w_3$, $F_2=e_2w_4w_5w_6$ erreicht eins. [Pairing.lean](../lean/Pairing.lean) beweist die komplexe Gram-Identität für die sechs konkreten Koordinaten und die Abschätzung der Summe.

Nach [VPositive21, §2](positive.md) gilt $\|F_1^2\|\le w$. Damit
$$
f\le 2\sqrt{ut}+w,\quad
 f^2\le(4u+4w/3)(t+3w/4)\le(4u+4w/3)d .
$$
Für die erste quadratische Abschätzung ist die Differenz genau $w(3\sqrt u-2\sqrt t)^2/3$. Zusammen mit (1) folgt $8d\,j_F+f^2\le12d^2$. Das komplementäre Testprodukt $[JCF]_{\mathrm{vol}}$ ist durch $\sqrt{c\,j_F}$ beschränkt. Wegen des Bigrads von $CF$ liefert das Supremum über diese $J$ exakt $\|CF\|$. Für komplexe Koeffizienten wählt man dafür den antilinearen Hodge-Stern. Also gilt Clouds Vorschlag
$$
\boxed{8d\|CF\|^2+cf^2\le12cd^2.}\qquad\text{(2)}
$$

### 3.1 Verbesserung der Konstante bei festem f

Die mittlere Abschätzung lässt sich umgehen. Für $\ell,\mu\ge0$, $\ell^2\le\mu(1/2+\mu)$ und $\ell\le1/6+\mu$ ergibt quadratische Ergänzung
$$
j_F+\ell f\le(3/2+\mu)d .
$$
Denn $2\ell\sqrt{ut}\le(1/2+\mu)u+\mu t$ und $\ell w\le(1/6+\mu)w$. Die allgemeine Aussage und der rationale Spezialfall $j_F+f/4\le1.604d$ stehen in [Family.lean](../lean/Family.lean). [TransferJ.lean](../lean/TransferJ.lean) setzt die Spaltenabschätzung, den Rest $\|F_1^2\|\le w$ als Eingabe und die Sektorrechnung zusammen.

Schreibe $r=f/d\in[0,1]$. Bis $r=4/5$ wähle $\ell=r/(4\sqrt{1-r^2})$ und $\mu=(1/\sqrt{1-r^2}-1)/4$. Danach wähle $\ell=1/3,\mu=1/6$. Das liefert für **jedes** normierte $J$
$$
\frac{j_F}{d}\le K_{\mathrm{lin}}(r)=
 \begin{cases}
  3/2-(1-\sqrt{1-r^2})/4 & 0\le r\le4/5,\\
  5/3-r/3 & 4/5\le r\le1.
 \end{cases} \qquad\text{(3)}
$$
Diese Wahl maximiert $\ell r-\mu$ innerhalb der angegebenen Familie. Die beiden Beschränkungen für $\ell$ schneiden sich bei $\mu=1/6$. Davor liefert die Ableitung von $r\sqrt{\mu(1/2+\mu)}-\mu$ den angegebenen inneren Punkt, danach ist $r(1/6+\mu)-\mu$ fallend oder konstant. (3) verbessert $3/2-r^2/8$ für $r>0$. Für große $r$ bleibt auch $1+\sqrt{(1-r^2)/2}$ aus der Vorarbeit relevant. Wir benutzen jeweils das Minimum. Schärfe der vollständigen Kurve wird nicht behauptet.

## 4. Eine Familie für die Ausgänge CE und CF

Normiere vorübergehend $c=d=e=1$. Verwende die von $CE$ bestimmte innere Basis aus [VPositive21, §7](positive.md). Seien $u',v'$ die Normen von $C$ in den Zeilen 12 und 34 bzw. in den vier übrigen Zeilen, $x,y'$ die entsprechenden Normen von $\star(JF)$. Dann $s\le u'^2$, $u'^2+v'^2=1$, $2x^2+y'^2\le2$. Ist $x^2+y'^2\le K$, folgt für $0\le p\le1$
$$
(1+p)x^2+y'^2\le(1-p)K+2p.
$$
Die Basen in §2 und hier dürfen verschieden sein, weil $K$ die Gesamtnorm desselben $JF$ beschränkt. Gewichtetes Cauchy liefert nach Rückkehr zu beliebigen positiven Massen
$$
\frac{|[JCF]_{\mathrm{vol}}|^2}{cd}\le
 \mathcal B(K,s,p):=((1-p)K+2p)\left(1-\frac{ps}{1+p}\right). \qquad\text{(4)}
$$
Ist $K$ von $J$ unabhängig, gilt dies auch für $g^2$. Bei einer testspezifischen Grenze gilt es für den Beitrag dieses Tests. Diese Unterscheidung ist für §5 entscheidend.

Für $1\le K<2$ und $0\le s<1$ minimiert man (4) mit
$$
p_*=\mathrm{clip}_{[0,1]}
 \left(\sqrt{\frac{2(K-1)s}{(2-K)(1-s)}}-1\right).
$$
Die Ableitung ist $(2-K)(1-s)-2(K-1)s/(1+p)^2$. Bei $s=1$ genügt $p=1$. Die Familie selbst ist für alle reellen $p\in[0,1]$ in [Family.lean](../lean/Family.lean) verifiziert. Die Minimierungsformel wurde analytisch hergeleitet.

## 5. Derselbe Test für BE und CF

Bei $v>0$ wähle $J=\star(2BE+2CF)/v$, bis auf eine gemeinsame Phase. Bei $v=0$ genügt ein beliebiger normierter Test. Dann
$$
v\le2|[JBE]_{\mathrm{vol}}|+Z,\qquad Z=2|[JCF]_{\mathrm{vol}}|\le2g\sqrt{cd}.
$$
Die beiden Beträge dürfen ihre Phasen verlieren, aber die Singulärwerte von $J$ sind **dieselben**. Ordne sie absteigend und setze $\Lambda=\lambda_1^2+\lambda_2^2\in[1/2,1]$.

Für jede äußere Vierform $D$ gilt $\|JD\|^2\le\Lambda\|D\|^2$. Die verschiedenen inneren Ausgänge sind orthogonal. Jedes äußere Vierermonom lässt nur zwei der sechs Achsen frei. Sein Beitrag wird daher höchstens mit der Summe der beiden größten quadrierten Singulärwerte gewichtet.

Teile jetzt die vier inneren Richtungen des Tests in die beiden größten und die beiden kleinsten. Die zugehörigen Massen von $F$ seien $d_1,d_2$. Die erste, von der Schiefnormalform unabhängige Zeilenabschätzung aus VPositive21 §2 ergibt
$$
j_F\le d+2\sqrt{\Lambda(1-\Lambda)d_1d_2}
 \le d(1+\sqrt{\Lambda(1-\Lambda)}).
$$
Der Test, der $BE$ stark macht, verliert also Spielraum bei $CF$. Dies ist eine neue Bedingung für $Z$, keine allgemeine Bedingung für das supremierte $g$.

Für die gemeinsame Richtung $H$ des Grad-vier-Ausgangs seien $U=|\langle H,E\rangle|^2$, $R=e-U$, $h=\sum_i\|\iota_{B_i}H\|^2$, $q=|\langle H,C^2\rangle|/c$ wie in VPositive21 §3. Mit $E=\langle H,E\rangle H+E_\perp$ erhält man
$$
\begin{aligned}
 m&\le 2\sqrt{aU}+2\sqrt{dh}+qc,\\
 v&\le X_0+Y_0+Z,\qquad y\le2\eta+f,\\
 X_0^2&\le4(b-h)U,\qquad Y_0^2\le4bR\Lambda,\qquad (X_0+Y_0)^2\le4be\Lambda,\\
 Z^2&\le4cd\,\mathcal B\left(\min\{K_{\mathrm{lin}},1+\sqrt{(1-r^2)/2},1+\sqrt{\Lambda(1-\Lambda)}\},s,p\right).
\end{aligned}\qquad\text{(5)}
$$
Hier wurde auf den Rest $E_\perp$ und auf $E$ jeweils die neue Abschätzung für $JD$ angewendet. Für den projizierten Teil genügt $\|BH\|^2=b-h$. Die nichtnegativen Rechenzeugen $X_0,Y_0$ kann man bei Bedarf proportional verkleinern, bis ihre Summe genau $2|[JBE]_{\mathrm{vol}}|$ beträgt. Die drei Zeilen dürfen nicht als unabhängige Maxima behandelt werden. [SameTest.lean](../lean/SameTest.lean) prüft das Gewicht der fehlenden zwei Achsen und die Zeilenabschätzung für $\|F\|=1$.

## 6. Was den dritten Kandidaten ausschließt

Aus [VPositive21, §7](positive.md) übernehmen wir $b=0.21$, $c=0.25$, $d=0.14$, $U=0.082$, $R=0.0055$, $h=0.198$, $f=0.0989$, $y=0.31$ und $v=0.568$. Damit ist $\eta\ge(y-f)/2=0.10555$. Da (4) mit $s$ fällt, darf man mit diesem Mindestwert rechnen.

**Festes Z.** Bei $Z=0.45$ gilt exakt
$$
Z^2-4cd(3/2-f^2/(8d^2))=\frac{138121}{112000000}>0.
$$
Das widerlegt den angesetzten Beitrag unabhängig von $g$. Bei bloßen Hilfsgrößen ist nur dieser konkrete Zeuge ausgeschlossen.

**Freie Werte.** Bei $g=1.18,\ Z=0.44$ ist $Z^2\le4cdg^2$, und mit $X_0=0.062,Y_0=0.067$ wäre die alte Summenschranke erfüllt. Selbst Clouds (4) mit $K=3/2-f^2/(8d^2)$ hält für alle $p$. Nach Multiplikation mit $1+p$ genügt eine quadratische Ergänzung. [Fourth.lean](../lean/Fourth.lean), freed, prüft dies.

**Gemeinsamer Test.** Für alle $\Lambda$ und $\rho^2\le\Lambda(1-\Lambda)$ gilt $0.4\Lambda+0.9165\rho\le0.7$ nach quadratischer Ergänzung um $(0.7,0.45825)$. Setze in (4) $K=1+\rho$, $p=0.325$. Verwende $2tx\le t^2+x^2$ für $X_0,Y_0,Z$ mit $t=0.06274,0.05687,0.44746$. Nach Einsetzen der drei Quadratschranken und der oberen Geraden für $\rho$ bleibt eine affine Funktion von $\Lambda$. Ihre Endwerte bei null und eins sind kleiner als $0.566867$ bzw. $0.567156$. Damit
$$
v\le X_0+Y_0+Z<0.567156<0.568.
$$
[SameTest.lean](../lean/SameTest.lean), eliminate, prüft den strikten Ausschluss bei $0.568$ ohne fixe Werte für diese drei Beiträge oder für $g$. [rational.py](../checks/shared/rational.py) prüft zusätzlich die angegebenen Endwerte. Es bleiben die anderen Blockdaten einschließlich $h$ fest. Dies ist kein Ausschluss des ganzen Punktes $(L,W)$.

## 7. Unabhängige Kontrolle der globalen Grenze

Angenommen $W\ge1243/1000$. Wie in [VPositive21, §5.1](positive.md) werden die beiden äußersten natürlichen Achsen skaliert und die gemeinsamen Reste nach Löschung verwendet. Die Definitionen High und Low stehen in [Bound.lean](../lean/Bound.lean). Der skalare Abschluss ergibt
$$
t_1\le0.7204,\quad j=t_{10}\ge0.08,\quad t_1+t_2+t_3<2.0196.
$$
Für die ersten beiden Grenzen genügen die Quadrate $(G-400(1-t_1)/351)^2$, $(t_1-0.7204)^2$ und $j^2$ in den alten Formeln. Der Dreierblock liefert im Widerspruchszweig
$$
W\le(1.785-0.40824\cdot2.0196)^2+(3-2.0196)^2/3<1.243 .
$$
Aus den zwei einfachen Schnitten mit den Parametern $(3.38,0.313)$ und $(5.57,0.63)$ sowie dem verschachtelten Schnitt mit $2.44,2.07,1.04$ folgen
$$
t_8+1.14j>0.39016,\quad t_8+2.1j>0.52263,\quad t_6+1.2t_8+1.6j>0.75769.
$$
Die quadratischen Ergänzungen erzeugt [cuts.py](../checks/shared/cuts.py) neu. Die Ziele prüft [Cuts.lean](../lean/Cuts.lean). Bei $L\le2.5601$ beweisen Clouds 54 Produkte aus den sechzehn nichtnegativen linearen Abständen auf der Spurebene $\sum t_i^2<56/27$. Die positive Differenz des Zertifikats ist $214647570307/1545615000000000$. Der Lean-Beweis steht in [CloudProducts.lean](../lean/CloudProducts.lean), nur der Namensraum wurde wegen der älteren Vorarbeit umbenannt.

Es bleibt $L\ge2.5601$. Für $v\le0.303$ reicht $W_0=W-v^2\le31/27$ aus VZero21. Größere $v$ sind durch $v^2+2y^2\le(4-L)^2/4$ auf $v\le0.73$ beschränkt. Es gelten weiterhin die gemeinsamen Stützen
$$
m+0.22v\le1.922-0.34644L,\qquad
  m+0.40v\le2.26-0.44424L.
$$
Mit $W\le m^2+v^2/2+(4-L)^2/8$ und Konvexität genügen die beiden Endpunkte von $[0.303,0.49]$ für die erste und von $[0.49,0.73]$ für die zweite Stütze. Die kleinsten Reserven pro Intervall sind größer als $0.0000962$ bzw. $0.005010$. [Supports.lean](../lean/Supports.lean) und [Global.lean](../lean/Global.lean) liefern den Widerspruch. Somit $W<1.243$ und $972p_2<91.561$. Der alte Kandidat mit $W=31/27$ gibt den unteren Wert 89.

Diese Verbesserung um $0.039$ auf der Skala $972p_2$ stammt aus Clouds neu gewählten Schnitten und Gewichten. Sie setzt wie bislang die analytischen Projektions- und Löschlemmata voraus. Die Rechnung ist von (2)–(5) unabhängig.

## 8. Ein skalares Hindernis für den Schluss unter 91

Die Beweisfrage ist, ob aus genau den verwendeten Ungleichungen bereits $972p_2<91$ folgt. Wir kombinieren die Eingaben für die Achsenrechnung in §7 mit einem Satz gemeinsamer Blockdaten und den zusätzlichen Bedingungen (2)–(5). Um die beiden Gruppen fester zu verbinden, behalten wir die innere Streuung
$$
I=\sum_{i=1}^4(t_i-L/4)^2
$$
bei. Mit $z$ als kleinster quadrierter Paarstärke von $\star H$ setze $k(z)=(\sqrt z+\sqrt{4-3z})/2$. Es gilt $0\le z\le1/3$. Wir messen die spurlosen inneren Beiträge durch die Hilbert–Schmidt-Normen $u_B=\|(T_{B,\mathrm{in}}+T_{F,\mathrm{in}})^\circ\|$ und $x_C=\|T_{C,\mathrm{in}}^\circ\|$. [VZero21, §§4 und 6](zero.md) liefert
$$
\begin{aligned}
 &I\le(u_B+x_C)^2,\quad h\le(1-z)b,\\
 &u_B^2+Q^2/(2(1-z))\le3(b-d)^2/4+2bd,\\
 &(qc)^2\le k(z)^2(c^2-x_C^2),
\end{aligned}
$$
wobei $Q$ für den Beitrag $2|\langle H,BF\rangle|$ steht. Der Hilfswert $P$ steht für den Beitrag aus $2AE$. Die Relaxation fordert $P^2\le4aU$, $Q^2\le4dh$ und $m\le P+Q+qc$. Der Buchstabe $P$ in der unabhängigen Dreierabschätzung hat eine andere Bedeutung.

### 8.1 Die Achsen

Beide Varianten 4A und 4B verwenden mit $\xi=\sqrt{7291/27000000}$ das geordnete Spektrum
$$
(0.726,0.726,0.534+\xi,0.534-\xi,0.505,0.251,0.181,0.181,0.181,0.181).
$$
Die Spur ist vier, die Quadratsumme $56/27$, $L=2.52$ und $I=100991/2700000$. Für 4B stehen in [Refined.lean](../lean/Refined.lean), axes, sämtliche Hilfswerte der einfachen und verschachtelten Achsenschranken. Die Dreierlöschung ist für alle normierten Richtungen durch die Diagonalmatrix mit Einträgen $0.071,0.071,0.187$ belegt. Ihre Summe beträgt $0.329$. Die punktweise Abschätzung folgt durch die Tangente von $(1-x)^2$ bei $x=2/3$.

### 8.2 Warum die erste Variante scheitert

[Fourth.lean](../lean/Fourth.lean) belegt für 4A die Bedingungen ohne Kopplung an $I$, bei $972p_2=91.04285407$. Für die zugehörigen Zahlen $b=0.21$, $c=0.25$, $d=0.14$, $h=0.198$, $Q=0.3329$ und $q=1$ erhält man jedoch $z\le0.058$, also $k(z)\le1.10$. Daraus folgen $u_B\le0.085$ und $x_C\le0.105$. Die Summe ist höchstens $0.190$, aber $I>0.190^2$. Der Satz cutA prüft den Widerspruch in Lean. Für einen Ausschluss ohne festes $Q$ müsste man die gesamte zulässige Variation von $P,Q,q$ einbeziehen.

### 8.3 Der aktuelle Kandidat 4B

| Größen | exakte Werte |
|---|---|
| $a,b,c,d,e$ | 0.309, 0.212, 0.254, 0.14, 0.085 |
| $U,R,h,q,g$ | 0.0796, 0.0054, 0.19, 0.985, 1.17 |
| $P,Q,X_0,Y_0,Z$ | 0.3135, 0.3224, 0.083, 0.059, 0.438 |
| $m,v,y$ | 0.886, 0.58, 0.32 |
| $f,\eta$ | 0.11, 0.105 |
| $\Lambda,\rho$ | 0.79, 0.40 |
| $z,k,u_B,x_C$ | 0.05, 1.09, 0.086, 0.108 |

Hier ist $k=1.09$ ein zulässiger Hilfswert unter $k(z)$. Der Zeuge $\rho=0.40$ erfüllt $\rho^2\le\Lambda(1-\Lambda)$. Der Wert $1.38$ in der Interpolationsrechnung ist eine für diesen Zeugen gewählte strengere Zahl als die erforderlichen Obergrenzen. Er ist keine universelle obere Schranke.

Es ergibt sich exakt
$$
W=0.886^2+0.58^2+0.32^2=1.223796,\qquad
 58+27W=91.042492.
$$
Der Beweis prüft insbesondere $W-v^2+v^2/320\le31/27$, die beiden älteren gemeinsamen Projektionsbedingungen, die variable $CF$-Grenze aus VPositive21, die gesamte Familie (4), die gemeinsame Testform im Umfang von (5) und die Kopplung an $I$. Der Test mit $K=1.38$ bei $g^2$ ist sogar für die optimierte Linie (3) ausreichend, da $f/d=11/14$ und $K_{\mathrm{lin}}(11/14)\ge1.38$. Dies wird zusätzlich mit rationalen Zahlen in [rational.py](../checks/shared/rational.py) geprüft.

**Aussagegrenze.** Der in Lean bewiesene Satz SharedJ.Refined.fourthB betrifft exakt die Definitionen Axes und Chan in [Refined.lean](../lean/Refined.lean). Er widerlegt den Schluss unter 91 aus dieser skalaren Relaxation. Die Hilfsgrößen sind Zahlen mit den angegebenen einseitigen Schranken. Es wurde keine gemeinsame Vierform und kein tatsächliches Paar von Matrizen $H,J$ konstruiert. Damit bleibt auch offen, ob eine tiefere Auswertung derselben Testform unter 91 führen kann.

Ein konkreter nächster Versuch betrifft die relativen Phasen und die Matrixelemente. Die Rechnung verliert bei $v\le2|[JBE]|+2|[JCF]|$ die relative Phase. Sie kontrolliert außerdem $Q$ und $Z$ über getrennte Normen desselben $F$. Ein gemeinsamer Gram-Test für die beiden linearen Funktionale auf $F$, verbunden mit den verschwindenden gemischten Einträgen von $T$, könnte 4B treffen. Das ist eine offene Hypothese.
