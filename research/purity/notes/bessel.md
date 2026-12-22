# Die vierte Achse, ein gemeinsames Budget und ein neuer skalarer Zeuge

Christof Krieg · MAAT · 22. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind. Die Kandidatennummern und offenen Fragen beziehen sich auf den jeweiligen Rechenstand.

## 1. Fragestellung

Für $X\in\Lambda^4\mathbb K^{10}$, $\mathbb K=\mathbb R$ oder $\mathbb C$, sei $\|X\|=1$ bei orthonormalen geordneten Monomen. Die auf Spur eins normierten Marginalen haben Reinheiten $p_i=\operatorname{tr}(\gamma_i^2)$. Es gelten $T=4\gamma_1$, $p_1=7/54$, $\operatorname{tr}(T^2)=56/27$, $W=\|X\wedge X\|^2$ und $972p_2=58+27W$. Die bisherigen geometrischen Voraussetzungen und die Herleitung der Normierungen sind in den [Vorarbeiten](shared.md) dokumentiert.

In der Zerlegung $4+6$ nach den ersten vier natürlichen Orbitalen heißen die Komponenten vom inneren Grad $4,3,2,1,0$ der Reihe nach $A,B,C,F,E$ mit Normquadraten $a,b,c,d,e$. Wir unterdrücken das Keilzeichen. Dann
$$
m=\|2AE+C^2+2BF\|,\quad v=\|2BE+2CF\|,\quad y=\|2CE+F^2\|,\quad W=m^2+v^2+y^2 .
$$
Sei $H$ die äußere Einheitsvierform nach Abspaltung des inneren Volumens in der Richtung des ersten Ausgangs. Setze $U=|\langle H,E\rangle|^2$, $R=e-U$, $h=b-\|BH\|^2$, $f=\|F^2\|$ und $\eta=\|CE\|$. Bei verschwindendem Ausgang kann die zugehörige Einheitsrichtung frei gewählt werden. Die Frage ist, ob der dritte gemischte Beitrag $Z$ und die beiden Beiträge aus $BE$ gleichzeitig so groß sein können wie bei [4B](shared.md).

## 2. Bessel mit demselben komplexen Funktional

Bei $v>0$ sei $J=\star(2BE+2CF)/v$, mit antilinearem Hodge-Stern. Die Volumenpaarung selbst ist bilinear. Bei $v=0$ genügt eine beliebige gemischte Einheitszweiform. In einer Singularbasis gilt $J=\sum_{i=1}^4\lambda_i e_iw_i$ mit absteigenden nichtnegativen $\lambda_i$. Für eine Matrix $U_0\Sigma V^\dagger$ verwendet man außen die Spalten von $\overline V$. Setze $\Lambda=\lambda_1^2+\lambda_2^2$, $K=1+\sqrt{\Lambda(1-\Lambda)}$ und $j=\|JF\|^2$.

Auf dem Raum äußerer Vierformen ist $\mathcal T(D)=[JBD]_{\rm vol}$ ein komplex lineares Funktional. Da im Ausgang von $JD$ die inneren Zeilen orthogonal sind und jedes äußere Monom nur zwei freie Achsen lässt, gilt $\|JD\|^2\le\Lambda\|D\|^2$. Komplementäres Cauchy liefert $\|\mathcal T\|^2\le b\Lambda$. Wähle $D\perp H$ normiert in Richtung von $E_\perp$ oder bei $R=0$ beliebig orthogonal. Dann
$$
x=|\mathcal T(H)|^2\le b-h,\qquad w=|\mathcal T(D)|^2,\qquad x+w\le b\Lambda .
$$
Die letzte Aussage folgt direkt durch Auswerten von $\mathcal T$ auf $\overline{\mathcal T(H)}H+\overline{\mathcal T(D)}D$. [Bessel.lean](../lean/Bessel.lean) prüft das komplexe Argument. Es folgt
$$
v\le X_0+Y_0+Z,\quad X_0=2\sqrt{Ux},\quad Y_0=2\sqrt{Rw},\quad Z=2|[JCF]_{\rm vol}|.
$$
Insbesondere ist die Einsetzung $x=b-h$ in die kombinierte Wurzelschranke nur bei $(b-h)e\le b\Lambda U$ sicher. Das trifft bei 4B zu. Die spätere lineare Rechnung braucht diese Zusatzannahme nicht.

## 3. Sektoren, vierte Achse und komplexe Phasen

Zerlege $F=F_0+F_1+F_2$ nach der Anzahl der Zusatzachsen $w_5,w_6$. Die drei Ausgänge unter Multiplikation mit $J$ sind orthogonal. Mit $u=\|F_0\|^2$, $t=\|F_2\|^2$ gilt
$$
f\le 2\sqrt{ut}+\|F_1^2\|,\qquad
 \|JF_0\|^2\le\Lambda u,\quad \|JF_2\|^2\le Kt.
$$
Für das erste Produkt paart man die vier komplementären äußeren Spalten. Die inneren Einsformen erfüllen $\|x\wedge y\|\le\|x\|\|y\|$. In $F_0$ bleiben bei einem vollen Paar genau zwei Paarplätze übrig. Ohne volles Paar ist kein Platz frei. Für $F_2$ und auch $F_1$ liefert die Aufteilung in zwei innere Zweiergruppen mit Teilmassen $d_1,d_2$ die Grenze $d_1+d_2+2\sqrt{\Lambda(1-\Lambda)d_1d_2}\le K(d_1+d_2)$, wie in [§5 der Vorarbeit](shared.md).

**Die Dreiergruppen.** Unter den 48 Eingängen des mittleren Sektors enthalten 24 kein volles Paar und erlauben jeweils nur eine Ergänzung. Ihr Faktor für das Normquadrat ist höchstens $\Lambda$. Die übrigen 24 bilden acht Dreiergruppen. Fixiere die einzelne aktive Außenachse und die Zusatzachse. Beide sind aus jedem Ausgang ablesbar. Die drei möglichen vollen Paare ergeben Eingänge $z_i$ und Ausgänge $\lambda_i z_j+\lambda_j z_i$ bis auf absorbierbare Vorzeichen. Sortiere innerhalb der Gruppe. Die zwei größten Gewichte haben Quadratsumme höchstens $\Lambda$. Das dritte Gewicht hat Quadrat höchstens $s=\lambda_3^2$ bei blockierter vierter Achse und sonst höchstens $t'=\lambda_4^2$.

Mit $a_i$ als Beträgen der drei Gewichte und $z_i$ jetzt als Beträgen der Eingänge gilt für $D=a_1^2+a_2^2$ die Identität
$$
\begin{aligned}
&8(D+2a_3^2)\sum_i z_i^2-7\sum_{i<j}(a_i z_j+a_j z_i)^2\\
={}&7(a_1z_1-a_2z_2)^2+(a_1z_1+a_2z_2-4a_3z_3)^2\\
&+(a_1z_2-a_2z_1)^2+(3a_3z_1-a_1z_3)^2+(3a_3z_2-a_2z_3)^2 .
\end{aligned}
$$
Damit folgt Clouds Gewicht auch direkt ohne Division. Die unabhängige Grenze $4/3$ steht in [Factors.lean](../lean/Factors.lean). Schreibe
$$
A_1=\min(4/3,8(\Lambda+2s)/7),\qquad B_1=\min(4/3,8(\Lambda+2t')/7).
$$
Für $G$ aus den beiden Dreiergruppen mit blockierter vierter Achse, $P=\|G\|^2$, $Q=\|F_1-G\|^2$, gilt
$$
\|JF_1\|^2\le A_1P+B_1Q,\quad
\Lambda\le B_1\le A_1\le4/3,\quad A_1+B_1\le16/7 .
$$
Hier ist das Paar $P,Q$ lokal auf diesen Abschnitt beschränkt. Es bezeichnet andere Größen als die beiden Beiträge zum ersten Ausgang im Datensatz.

**Kürzerer Beweis bei $P>Q$.** Teile alle Monome von $F_1$ danach auf, ob sie $w_4$ enthalten. Der erste Teil $S$ enthält ganz $G$ und eventuell weitere Monome der Masse $r_0$. Der zweite Teil $T'$ enthält kein $w_4$. Dann $S^2=0$ wegen der Wiederholung und $(T')^2=0$, weil für sechs äußere Indizes nur fünf Achsen übrig sind. Die zwölf äußeren Dreierspalten zerfallen in sechs Komplementpaare. Für die zugehörigen inneren Vektoren $u_i,v_i$ folgt unabhängig von komplexen Phasen
$$
\|F_1^2\|^2=4\left\|\sum_i\pm u_i\wedge v_i\right\|^2
 \le 4(P+r_0)(Q-r_0).
$$
Das ist stets höchstens $(P+Q)^2$. Bei $P\ge Q$ beträgt der zusätzliche Gewinn gegenüber $4PQ$ genau $4r_0(P-Q+r_0)\ge0$. Alle Randfälle einschließlich $Q=0$ sind erfasst. Der Fall $P=4/5,Q=1/5$ im [Test](../checks/bessel/stress.py) erreicht $4PQ$.

**Unabhängige Kontrolle der Phasenwahl.** Auf der von Cloud betrachteten Ebene schreibe die symmetrische Bilinearform als $2rxy+sy^2$. Die Voraussetzung $|2rxy+sy^2|\le |x|^2+|y|^2$ folgt für normierte innere Tests aus der eben gezeigten allgemeinen Normgrenze durch Cauchy. Bei $s\ne0$ setzt man $(x,y)=(s\bar r,|s|)$. Beide Summanden haben die Phase von $s$, und nach Division durch $|s|^2$ folgt $|s|\le1-|r|^2$. Bei $s=0$ nimmt man $(\bar r,1)$. [Groups.lean](../lean/Groups.lean) prüft beide Wege. Das äußere Produkt der Vierformen ist symmetrisch und komplex bilinear. Die Konjugation gehört hier zur Wahl der Testkoordinaten.

## 4. Alle Stützparameter und der Ausschluss ohne Gitter

Für jedes $\ell\ge0$ gilt
$$
j+\ell f\le M d,\quad
 M=\max\left\{\min\left(K+\ell,\frac87+\sqrt{(4/21)^2+\ell^2}\right),
 \frac{\Lambda+K+\sqrt{(\Lambda-K)^2+4\ell^2}}2\right\}.
$$
Für die Sektoren 0 und 2 genügt das größte Eigenwertproblem der Matrix mit Diagonale $\Lambda,K$ und Nebeneintrag $\ell$. Für den mittleren Sektor gilt stets $K+\ell$. Bei $P\le Q$ genügt zusätzlich $8/7+\ell$. Bei $P\ge Q$ nutzt man $A_1P+B_1Q\le(4/3)P+(20/21)Q$ mit der Komplementpaarung. Die zweite Matrix hat also Diagonale $4/3,20/21$ und Nebeneintrag $\ell$. [Envelope.lean](../lean/Envelope.lean) umfasst die Eigenwerte, den allgemeinen Schluss und folgende neue Stütze für $\ell=1/5$,
$$
\boxed{j+f/5\le(1.7175-0.298\Lambda)d.}
$$
Setze $N=1.7175-0.298\Lambda$ und $\rho=\sqrt{\Lambda(1-\Lambda)}$. Es gilt $N-\Lambda\ge0.419$ und mit $z=\Lambda-0.674$
$$
N-1-\rho\ge0.0478+0.0736z+0.9z^2 .
$$
Der Nachweis benutzt $\rho^2=\Lambda(1-\Lambda)$ und das Quadrat $(\rho-0.46875)^2$. Nach Multiplikation mit $N-\Lambda$ ersetzt man den Faktor vor $0.9z^2$ durch die untere Grenze $0.419$. Die verbleibende Quadratik ist größer als $1/25$. Auch $(N-4/3)(N-20/21)\ge1/25$ bei $N\ge1.4195$. Damit folgen beide Matrixbedingungen ohne Unterteilung.

Clouds Programm hat bei 50, 500 und 5000 Intervallen die erwarteten Werte geliefert. Der letzte assert im Eingangsprogramm prüft nur das feinste Gitter. [rational.py](../checks/bessel/rational.py) prüft die Schranke explizit für jedes Gitter, mit höherer rationaler Wurzelauflösung. Für die gröbste Unterteilung folgt $v<0.575989552$. Die Rechnung mit nur einer Stütze liefert unabhängig davon $v<0.57550$.

## 5. Freie Projektionen und ein gemeinsamer linearer Schnitt

Für $c,d,e>0$ liefert die [gewichtete Projektion](shared.md) mit $p\in[0,1]$
$$
Z^2\le4((1-p)j+2pd)\left(c-\frac{p}{1+p}\frac{\eta^2}{e}\right).
$$
Die für $CE$ gewählte innere Normalbasis und die Singularbasis von $J$ müssen nicht übereinstimmen. Der Übergang verwendet nur die basisunabhängige Norm $j$. Bei $e=0$ lässt man den Quotienten weg, also wählt man den Verlust null. Bei $c=0$ oder $d=0$ verschwindet $Z$. Diese Behandlung vermeidet die Division durch eine verschwindende Masse.

Setze
$$
\alpha=1592/837,\quad \beta=1867417/10600000,\quad
 \tau=151/140,\quad \sigma=83\tau/500,\qquad p=17/100 .
$$
Mit $\alpha\ge\beta$ folgt durch quadratische Ergänzung
$$
X_0+Y_0\le \alpha x+\beta w+U/\alpha+(e-U)/\beta
 \le(\alpha-\beta)(b-h)+\beta b\Lambda+(1/\alpha-1/\beta)U+e/\beta .
$$
Die gewichtete Ungleichung für $Z$ ergibt
$$
Z\le\tau(0.83 j+0.34d)+c/\tau-\frac{17\eta^2}{117\tau e}.
$$
Nutze die Stütze aus §4 und $\sigma y\le 2\sigma\eta+\sigma f$. Das $f$ fällt heraus, und $2\sigma\eta-17\eta^2/(117\tau e)\le 117\sigma^2\tau e/17$. Insbesondere braucht man weder $y>d$ noch $y\ge f$. Insgesamt gilt
$$
\begin{aligned}
 v+\sigma y\le{}&
 (\alpha-\beta)(b-h)+\beta b\Lambda+(1/\alpha-1/\beta)U+e/\beta\\
 &+\tau\big[0.83(1.7175-0.298\Lambda)+0.34\big]d+c/\tau+117\sigma^2\tau e/17 .
\end{aligned}
$$
Diese neue Ungleichung gilt für veränderliche Blockmassen. Sie ist affin in $\Lambda$ bei festen Massen. Das Gewicht $\beta$ wurde so gewählt, dass für $b=0.212,d=0.14$ der gesamte Koeffizient von $\Lambda$ verschwindet. Bei $(a,b,c,d,e)=(0.309,0.212,0.254,0.14,0.085)$ folgt
$$
\boxed{
 v+\frac{15312171971}{8872200000}(h-0.19)
   +\frac{15312171971}{2972927864}(U-0.0796)
   +\frac{12533}{70000}(y-0.32)<0.57550 .
}
$$
Die exakte rechte Seite vor Aufrundung beträgt ungefähr $0.575494535069$. Damit gilt bei $v\ge0.58$ und $y\ge0.32$
$$
U\ge0.0796\Longrightarrow h<0.187393,\qquad
 h\ge0.19\Longrightarrow U<0.078727 .
$$
Bei festem $U=0.0796$, $h=0.19$, $y=0.32$ und $m=0.886$ folgt $972p_2<90.9021$. Dies ist eine bedingte Punktschranke. Die lineare Rechnung steht in [Free.lean](../lean/Free.lean), die separate feste Rechnung in [Exclude.lean](../lean/Exclude.lean).

## 6. Kandidat 5 überlebt die gesamte Stützfamilie

**Status.** Dies ist ein Zahlenbeispiel für das System notwendiger Bedingungen in [Fifth.lean](../lean/Fifth.lean) und [Link.lean](../lean/Link.lean). Es ist kein Vektor aus 210 Determinantenamplituden. Die Suche mit freiem $U,h$ diente der Konstruktion. Der Nachweis der angegebenen Werte braucht keine numerische Optimierung.

Wir behalten das gesamte Besetzungsspektrum von 4B. Mit $\xi=\sqrt{7291/27000000}$ ist es
$$
(0.726,0.726,0.534+\xi,0.534-\xi,0.505,0.251,0.181,0.181,0.181,0.181).
$$
Damit $L_4=2.52$, $\sum t_i^2=56/27$, $I=\sum_{i\le4}(t_i-L_4/4)^2=100991/2700000$. Der vollständige Achsenzeuge steht in [Refined.lean](../lean/Refined.lean). Für den neuen Kanalzeugen gilt

| Größe | 4B | 5 |
|---|---|---|
| $a,b,c,d,e$ | 0.309, 0.212, 0.254, 0.14, 0.085 | unverändert |
| $m,v,y$ | 0.886, 0.58, 0.32 | unverändert |
| $U,R,h$ | 0.0796, 0.0054, 0.19 | 0.079, 0.006, 0.1825 |
| $q,g$ | 0.985, 1.17 | 1, 1.14 |
| $P_{AE},Q_{BF}$ | 0.3135, 0.3224 | 0.3124, 0.3196 |
| $X_0,Y_0,Z$ | 0.083, 0.059, 0.438 | 0.096, 0.057, 0.427 |
| $f,\eta$ | 0.11, 0.105 | 0.09, 0.115 |
| $\Lambda,\rho$ | 0.79, 0.40 | 0.8, 0.4 |
| $z,k,u_B,x_C$ | 0.05, 1.09, 0.086, 0.108 | 0.065, 1.10, 0.09, 0.104 |
| $r$ in der früheren Zeilenabschätzung | 0.057 | 0.068 |

Die drei Summen $P_{AE}+Q_{BF}+qc$, $X_0+Y_0+Z$, $2\eta+f$ treffen exakt $m,v,y$. Für Bessel setze $x=X_0^2/(4U)$ und $w=Y_0^2/(4R)$. Die Reserve $b\Lambda-x-w$ ist $15991/3160000$. Verwende $j/d=1.325$. Die gewichtete Familie hält sogar für $g^2=1.14^2$ und damit für $Z^2/(4cd)$ für alle $0\le p\le1$. Das sieht man durch Multiplikation mit $1+p$ und quadratische Ergänzung.

**Ein Zertifikat für das ganze Kontinuum.** Die Matrix des Sektorpaars 0 und 2 hat Diagonale $0.8,1.4$. Der Rayleigh-Quotient am Vektor $(3,8)$ liefert
$$
M(\ell)\ \ge\ \frac{9\cdot0.8+64\cdot1.4+48\ell}{73}
 =1.325+\frac3{2920}+\left(\frac{0.09}{0.14}+\frac{15}{1022}\right)\ell .
$$
Also $j+\ell f\le M(\ell)d$ für jedes $\ell\ge0$. Im skalaren Sektorsystem kann man sogar die drei Massen $d(9,0,64)/73$ einsetzen. Das erfüllt alle Voraussetzungen von VB.Pieces. Dieser Zusatz ist eine zulässige Beispielwahl. Ein zusätzlicher Test sollte möglichst auch andere Sektormassen erlauben.

Somit gilt wiederum $W=1.223796$ und $972p_2=91.042492>91$. Der strengere Schluss unter 91 kann aus diesen skalaren Bedingungen allein nicht folgen. Der alte Satz über 4B bleibt als Aussage zu einer schwächeren Relaxation gültig.

## 7. Unabhängige Verbesserung der globalen Obergrenze

Hier bleiben die geometrischen Eingaben der [bisherigen globalen Rechnung](shared.md) gleich. Der Widerspruchszweig beginnt jetzt bei $W\ge497/400$. Der Buchstabe $j$ in den Achsenmodulen steht dort für $t_{10}$, nicht für das Normquadrat aus §2. [FreshGlobal](../lean/FreshGlobal.lean) und [FreshUpper](../lean/FreshUpper.lean) liefern
$$
t_1\le0.7206,\quad t_{10}\ge0.08,\quad t_1+t_2+t_3<2.0200 .
$$
Bei denselben Skalierungen und geänderten Schwellen liefert [FreshCuts](../lean/FreshCuts.lean)
$$
t_8+1.14t_{10}>0.38994,\quad t_8+2.10t_{10}>0.52228,\quad
 t_6+1.2t_8+1.6t_{10}>0.75719 .
$$
Unter $L_4\le2.5578$ ergeben die neun Ordnungsdifferenzen, die zwei Extremschranken, beide oberen Teilsummen und diese drei unteren Schnitte 16 nichtnegative Größen. Eine neu bestimmte positive Linearkombination von 54 Produkten dieser Größen gibt auf der Spurebene vier
$$
\sum_i t_i^2\le\frac{118729766990309}{57245000000000}
 =\frac{56}{27}-\frac{16291261657}{1545615000000000}.
$$
Das widerspricht der fixierten Reinheit. Also $L_4>2.5578$. Die Unterstützung der Produkte wurde explorativ per linearer Optimierung gesucht. [spectral.py](../checks/bessel/spectral.py) rekonstruiert die Koeffizienten aus der festen Liste mit rationaler Arithmetik. Die Polynomidentität ist in [FreshProducts.lean](../lean/FreshProducts.lean) geprüft.

Für $v\le0.307$ genügt $W-v^2\le31/27$. Sonst nutze $v^2+2y^2\le(4-L_4)^2/4$, also $v\le0.73$ und $W\le m^2+v^2/2+(4-L_4)^2/8$. Aus [Support91](../lean/Support91.lean) erhalten wir mit einem neuen ersten Gewicht und zwei älteren Gewichten $m+\tau'v\le D-\lambda L_4$. Für die neue Zeile ist der Tangentenpunkt $1.1457$. Die obere Quadratik in $v$ ist konvex. Es genügen jeweils beide Intervallenden.

| Intervall | $\tau'$ | $D$ | $\lambda$ | oberer Endwert, aufgerundet |
|---|---:|---:|---:|---:|
| $[0.307,0.36]$ | 0.18 | 1.864670 | 0.3293282 | 1.242312 |
| $[0.36,0.49]$ | 0.22 | 1.922 | 0.34644 | 1.241368 |
| $[0.49,0.73]$ | 0.40 | 2.26 | 0.44424 | 1.240713 |

Alle Ergebnisse sind kleiner als $497/400$. [FreshSupports.lean](../lean/FreshSupports.lean) liefert den Abschluss. Insgesamt ist der neue analytische Stand unter den dokumentierten Voraussetzungen
$$
\boxed{89\le\max 972p_2<91.5475.}
$$
Die Verringerung beträgt exakt $0.0135$ auf der Skala $972p_2$. Für die untere Grenze siehe den Paarzeugen in [VZero21](zero.md). Der globale Beweis benutzt weder die neue Stützfamilie noch den konkreten Kandidaten. Der Abschluss in Lean beginnt bei den expliziten Eingaben von FreshCap.scalar_cap. Die Übertragung aller Voraussetzungen aus einer beliebigen 210-komponentigen Vierform bleibt teilweise analytisch.

## 8. Was für einen nächsten Ausschluss fehlt

Die lineare Stütze betrachtet $F_0F_2$ und die Verstärkung durch $J$ über ihre getrennten Normschranken. Die komplementären Spalten, die $F_0F_2$ groß machen, könnten in einer Richtung liegen, die den beiden Operatoren $F_i\mapsto JF_i$ wenig hilft. Ein direkter Test wäre, für jede innere Einheitszweiform $D$ das gemeinsame Maximum von $\|JF_0\|^2+\|JF_2\|^2+2\ell\operatorname{Re}\langle D,F_0F_2\rangle$ bei fester Gesamtmasse auszuwerten. Das äußere Volumen ist dabei abgespalten. Für komplexe Koeffizienten ist dieses Problem reell quadratisch. Eine beliebige relative Phase ist zulässig. Der mittlere Sektor bleibt zusätzlich zu prüfen. Aus dem Scheitern allein der oben gewählten Massen $9:0:64$ folgt noch kein Ausschluss des ganzen Punktes.
