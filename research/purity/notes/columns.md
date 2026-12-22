# Die vier Spalten von JF₂ und die Richtung von F²

Christof Krieg · MAAT · 22. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind. Die Kandidatennummern und offenen Fragen beziehen sich auf den jeweiligen Rechenstand.

## 1. Fragestellung und Antwort

Für eine normierte reelle oder komplexe Vierform in zehn Orbitalen bei $p_1=7/54$ gilt mit der [bisherigen Normierung](bessel.md) $972p_2=58+27W$. Zerlege den Raum in vier innere und sechs äußere Orbitale, die Form nach innerem Grad $4,3,2,1,0$ in $A,B,C,F,E$. Ihre Normquadrate heißen $a,b,c,d,e$. Produkte sind Keilprodukte. Die Monome mit steigenden Indizes sind orthonormal. Setze
$$
m=\|2AE+C^2+2BF\|,\quad v=\|2BE+2CF\|,\quad y=\|2CE+F^2\|,\quad W=m^2+v^2+y^2.
$$
Für jede normierte gemischte Zweiform $J$ seien $\lambda_i$ ihre vier absteigenden nichtnegativen Singularwerte, $x_i=\lambda_i^2$, $\Lambda=x_1+x_2$, $j=\|JF\|^2$ und $f=\|F^2\|$. Die folgende Stütze benötigt weder das Reinheitsniveau noch feste Massen der drei Teile von $F$.
$$
\boxed{j+0.35 f\le(1.4995+|\Lambda-0.8|)d,\qquad 1/2\le\Lambda\le1.}
$$
Am Mittelpunkt verbessert sie Clouds Konstante 1.50015. Beide sind hinreichend. Die neue Stütze ist für einige andere Werte von $\Lambda$ schwächer als frühere Schranken. Man darf das Minimum verschiedener gültiger Obergrenzen nehmen.

Für die **übrigen Daten von Kandidat 5** beweisen wir in §6 eine zweite Aussage. Die Ungleichung $v\ge0.58$ scheitert selbst mit freiem $f,j$ und $|\Lambda-0.8|\le0.003$. Der [neue skalare Zeuge 6B](../lean/Sixth.lean) ändert insbesondere $h$. Er benennt eine Grenze der verwendeten notwendigen Bedingungen. Der analytische globale Stand aus [VBessel21, §7](bessel.md) bleibt $89\le\max 972p_2<91.5475$ unter den dort dokumentierten Voraussetzungen.

## 2. Die Spaltenformel und ihre Vorzeichen

Schreibe $J=\sum_i\lambda_i e_iw_i$. Bei einer komplexen Matrix $U\Sigma V^\dagger$ verwendet man außen die Spalten von $\overline V$. Die letzten beiden äußeren Richtungen ergänzen die ersten vier. Zerlege $F=F_0+F_1+F_2$ nach der Anzahl dieser Zusatzachsen. Die drei $JF_i$ sind orthogonal und $F^2=2F_0F_2+F_1^2$.

Verwende innere Spalten $X_i,Y_i$ mit
$$
F_0=\sum_{i=1}^4(-1)^{i-1} X_i\,w_1\cdots\widehat w_i\cdots w_4,\qquad
 F_2=\sum_{i=1}^4Y_i\,w_iw_5w_6 .
$$
Beim Sortieren von $F_0F_2$ überquert die zweite innere Einsform drei äußere Faktoren, danach wandert $w_i$ an $4-i$ Faktoren vorbei. Das Gesamtvorzeichen ist positiv. Nach Abspalten des äußeren Volumens bleibt $\sum_i X_i\wedge Y_i$. Weiter gilt
$$
\|JF_0\|^2=\sum_{i<j}|\lambda_jX_{ij}-\lambda_iX_{ji}|^2\le\Lambda\|X\|_F^2.
$$
Setze $z_i=Y_{ii}$. In $JF_2$ gehen zwei Diagonaleingänge zum selben Ausgang mit Koeffizient bis auf Gesamtvorzeichen $\lambda_i z_j+\lambda_j z_i$. Ein Nebeneingang $Y_{ij}$ hat für $k\ne i,j$ einen eigenen Ausgang. Inneres und äußeres Indexpaar haben genau $k$ gemeinsam, also ist der Eingang eindeutig. Ausmultiplizieren liefert
$$
\|JF_2\|^2=\left|\sum_i\lambda_i z_i\right|^2+
\sum_i(1-2x_i)|z_i|^2+\sum_{i\ne j}(1-x_i-x_j)|Y_{ij}|^2.
$$
[Formula.lean](../lean/Formula.lean) beweist die komplexe Identität ab den gruppierten Ausgängen. Die Zuordnung der Monome ist das vorstehende analytische Argument.

## 3. Inverser Operator und direkter Beweis

Teste das innere Produkt von $F_0F_2$ gegen eine normierte innere Zweiform mit schiefsymmetrischer Koeffizientenmatrix $D$. Setze $T=\overline D$, $P=T^\dagger T$, $a_i=P_{ii}$. Die Paarung ist $\sum_i X_i^T T Y_i$. Die Konjugation gehört zur Testform. Die Kontraktion einer Einheitszweiform mit einem Einheitsvektor hat Norm höchstens eins, wie man in einer Basis mit diesem ersten Vektor sieht. Daher $0\le P\le I$ und $\sum a_i=2$, denn jeder Zweiformkoeffizient steht zweimal in der Matrix.

Seien $M=1.4995$, $\ell=0.35$, $R_0=\ell^2/(M-0.8)=245/1399$ und $M_\Lambda=M+|\Lambda-0.8|$. Young liefert
$$
2\ell\left|\sum_i X_i^T T Y_i\right|
\le 0.6995\|X\|_F^2+R_0\sum_i\|TY_i\|^2.
$$
Es gilt $\Lambda+0.6995\le M_\Lambda$. Die kleinste verfügbare Differenz pro Spalte ist $k_i=M_\Lambda-1+x_i+\min_{j\ne i}x_j$.

Für $0\le r<k$, $Y=ze+u$, $e$ normiert, $u\perp e$, $a=\|Te\|^2$ gilt
$$
r\|TY\|^2\le k\|u\|^2+L(r,k,a)|z|^2,\qquad L(r,k,a)=\frac{rka}{k-r+ra}.
$$
**Kontrolle der Inversen.** Bei $A=kI-rP$ ist der kleinste Wert von $\langle Y,AY\rangle$ bei fester Koordinate $z$ gleich $|z|^2/\langle e,A^{-1}e\rangle$. Der Gleichheitsvektor ist das passende Vielfache von $A^{-1}e$. Auf dem Spektrum $[0,1]$ ist $(k-rt)^{-1}$ konvex. Die Sekante gibt eine obere Schranke für den Nenner. Nach Inversion erhält man die benötigte untere Schranke für das Minimum. Die Richtung der Ungleichung stimmt.

**Alternative ohne Inverse.** Setze $\theta=(k-r)/(k-r+ra)$ und spalte $TY=T((1-\theta)ze+u)+T(\theta ze)=V+W'$. Dann
$$
r\|V+W'\|^2\le k\|V\|^2+\frac{rk}{k-r}\|W'\|^2 .
$$
Die Kontraktion im ersten Term und die exakte Norm im zweiten liefern nach Einsetzen dieselbe Formel. [Inverse.lean](../lean/Inverse.lean) prüft dies für jede komplexe lineare Kontraktion.

## 4. Vier gekoppelte Spaltenverluste

Verwende $r=R_0$. Die Funktion $L$ fällt mit $k$, da der Zähler der Ableitung nach $k$ gleich $-r^2a(1-a)$ ist. Für $\delta=|\Lambda-0.8|$ gilt $k_i\ge M-\Lambda+\delta\ge0.6995$. Fall I nutzt zusätzlich $x_1\ge\Lambda/2$ und $x_2\ge\Lambda-0.43$. Fall II nutzt $x_1\ge0.43$. Die Tabelle gibt gemeinsame rationale Gewichte. In den letzten beiden Spalten sind die unteren Schranken wegen $x_3+x_4=1-\Lambda$ gleich. Alle vier $a_i$ gehen einzeln ein.

| Fall | Spalte | Untergrenze $k$ | $p$ | $c_0$ | $u_0$ |
|---|---|---:|---:|---:|---:|
| I, $x_1\le0.43$ | 1 | .8995 | .27828 | .197403 | .04787 |
| I | 2 | .8695 | .27828 | .197502 | .04787 |
| I | 3, 4 | .6995 | 1.08742 | .03459 | .04787 |
| II, $x_1\ge0.43$ | 1 | .9295 | .25851 | .205556 | .04775 |
| II | 2 | .6995 | .30415 | .188374 | .04775 |
| II | 3, 4 | .6995 | 1.09278 | .034116 | .04775 |

Für eine Zeile setze $t=k-r+ra$, $n=(M-1)t-rka$ und
$$
H(a)=4pnt-\big((1-2c_0-2u_0a)t+pn\big)^2.
$$
Die positive Quartik auf $[0,1]$ liefert $x\le(px+c_0+u_0a)(M-1+2x-L)$, denn
$$
8pt\big[(n+2tx)(px+c_0+u_0a)-xt\big]
 =H(a)+\big[(4px+2c_0+2u_0a-1)t+pn\big]^2 .
$$
[Die unabhängige Prüfung](../checks/columns/rational.py) entwickelt die Quartiken direkt, rechnet in Bernstein-Koeffizienten um und halbiert mit de Casteljau. Für Clouds vier Zeilen entstehen wieder $6+6+1+1$ Blätter und das Gesamtbudget $8999689/9000000$. Der kleinste untere Bernstein-Wert ist positiv. Für die neuen Zeilen entstehen $2+2+1+1$ und $4+5+1+1$ Blätter. [Lean](../lean/Certificates.lean) verwendet dafür eigene Nichtnegativitätszertifikate. Es genügen je drei Polynome, da Spalten 3 und 4 identische Parameter haben.

Mit $w_i=p_ix_i+c_{0i}+u_0a_i$ und $\sum a_i=2$ folgt für $\Lambda=0.8$ in I die Summe $0.999933$ und in II höchstens $0.9999128$. Im zweiten Fall maximiert $x_1=0.43$ die Summe der ersten beiden Gewichtsterme, da $p_1<p_2$. Bei freiem $\Lambda$ ist der Zuwachs höchstens $\max(0,0.8-\Lambda)$, weil $0<p_3-p_2<1$.

Schreibe $D_0=\sum_i(M-1+2x_i-L(r,k_i,a_i))|z_i|^2$ und $S=\sum_i|z_i|^2$. Gewichtetes Cauchy liefert
$$
\left|\sum_i\lambda_i z_i\right|^2\le \min\{S,(1+\delta)D_0\}\le D_0+\delta S .
$$
Die letzte Abschätzung folgt durch die Fälle $S\le D_0$ und $D_0\le S$. Damit ist auch die Diagonale für variables $\Lambda$ abgedeckt. Zusammen mit §§2–3 ergibt dies den Faktor $M_\Lambda$ für die Sektoren 0 und 2 einschließlich $2\ell\|F_0F_2\|$. Die Gewichte wurden gemeinsam gesucht. Ein Optimalitätsanspruch wäre unbegründet.

## 5. Der mittlere Sektor ohne Intervallgitter

Die [acht Dreiergruppen](bessel.md) liefern eine kurze Rechnung. In einer Gruppe mit zwei großen Gewichten von gemeinsamer Quadratmasse höchstens $\Lambda$ und einem dritten vom Quadrat höchstens $s$ sei $u$ die Norm der ersten zwei Eingänge und $v'$ der Betrag des dritten. Cauchy für den Ausgang der ersten beiden und die Dreiecksungleichung für die übrigen ergeben
$$
\Lambda u^2+(\sqrt s\,u+\sqrt\Lambda\,v')^2
 \le g(\Lambda,s)(u^2+v'^2),\qquad
 g(\Lambda,s)=\Lambda+\frac{s+\sqrt{s(s+4\Lambda)}}2 .
$$
Der Faktor ist die größere Eigenzahl der zugehörigen Zweiermatrix. Die Gruppe blockiert genau eine aktive äußere Richtung. Blockiert sie Achse 4, verwende $s=x_3$, andernfalls $t=x_4$. Gruppen ohne volles Paar haben höchstens den Faktor $\Lambda$. Mit $A'=g(\Lambda,s)$ und $B'=g(\Lambda,t)$ ist daher $j_1\le A'P+B'Q$, wobei $P$ nur die Dreiergruppen mit blockierter vierter Achse zählt und $Q$ den Rest.

Sortiert man alle zwölf äußeren Dreierspalten nach Anwesenheit von $w_4$, haben beide Teile Quadrat null. Der erste enthält $P$. Für eine Zusatzmasse $r'\in[0,Q]$ gibt komplementäres Cauchy
$$
\|F_1^2\|\le2\sqrt{(P+r')(Q-r')}\le P+Q .
$$
Bei $P\ge Q$ gilt zusätzlich $\|F_1^2\|\le2\sqrt{PQ}$. Bei $P\le Q$ genügt $(A'+B')/2+\ell$. Beide Fälle deckt die größte Eigenzahl der Matrix mit Diagonale $A',B'$ und Nebeneintrag $\ell$ ab.

**Rationale Kontrolle.** Die 1.000 Teilintervalle von Cloud sind korrekt. Bei unabhängig nach oben gerundeten Quadratwurzeln bleibt die Determinantenreserve größer als 0.0008325 für $M=1.50015$ und $\Lambda=0.8$.

**Stärkeres Argument.** Es genügt nun $M=1.4995$ für jedes $\Lambda$. Die beiden Wurzeln erfüllen $(A'-\Lambda)^2=sA'$ und entsprechend für $B'$. Aus $\Lambda+s+t=1$ folgt für $p=A'B'$
$$
(A'+B')(p+\Lambda^2)=(1+3\Lambda)p .
$$
Setze $T=3M/4+1/3$. Direktes Ausmultiplizieren liefert
$$
\begin{aligned}
 &\big((M-A')(M-B')-\ell^2\big)(p+\Lambda^2)\\
 &=(M^2-\ell^2-T^2)(p+\Lambda^2)+(p-\Lambda T)^2
    +p\big(\Lambda-(3M/4-1/3)\big)^2 .
\end{aligned}
$$
Hier ist $M^2-\ell^2-T^2=206063/576000000>0$. Außerdem ist $g\le4/3$, denn $(4/3-\Lambda)^2-(1-\Lambda)4/3=(\Lambda-2/3)^2$ und $s,t\le1-\Lambda$. Das beweist $j_1+\ell\|F_1^2\|\le M(P+Q)$ ohne Raster. Zusammen mit §4 folgt die Stütze in §1. [Middle.lean](../lean/Middle.lean) und [Joint.lean](../lean/Joint.lean) prüfen die Rechnung ab den angegebenen Gruppen- und Spaltenbedingungen.

## 6. Ausschluss von 5 mit freien Größen

Sei $J=\star(2BE+2CF)/v$ für $v>0$ mit antilinearem Hodge-Stern. Der Fall $v=0$ ist für den Ausschluss trivial. Definiere $Z=2|[JCF]_{\rm vol}|$, $\eta=\|CE\|$. Für die äußere Einheitsrichtung $H$ des ersten Ausgangs nach Abspaltung des inneren Volumens seien $U=|\langle H,E\rangle|^2$, $R=e-U$, $h=b-\|BH\|^2$. Für die beiden Teile von $BE$ liefert [Bessel mit demselben J](bessel.md)
$$
v\le X_0+Y_0+Z,\quad X_0^2\le4Ux,\quad Y_0^2\le4Rw,\quad x\le b-h,\quad x+w\le b\Lambda .
$$
Wir benutzen auch die [gewichtete Projektion](shared.md) für $0\le p\le1$
$$
Z^2\le4((1-p)j+2pd)\left(c-\frac{p}{1+p}\frac{\eta^2}{e}\right).
$$
Fixiert sind in diesem Abschnitt $b=.212,c=.254,d=.14,e=.085,U=.079,R=.006,h=.1825$ und $y\ge.32$. Die Sektormassen von $F$ bleiben frei.

**Erste Kontrolle.** Für $\Lambda=.8$ und $f=.09$ gilt $\eta\ge.115$. Mit $p=.096$ erhält man folgende aufgerundete Zahlen. Die gemeinsame Bessel-Grenze ist $X_0+Y_0\le .154536710178$, da $(b-h)e\le b\Lambda U$ und somit das Maximum bei $x=b-h$ liegt.

| Rechnung | $j/d$ höchstens | $Z$ höchstens | $v$ höchstens |
|---|---:|---:|---:|
| Cloud | 1.27515 | .42545560815 | .579992318328 |
| Vier gekoppelte Spalten | 1.27450 | .425362643766 | .579899353941 |

Der zweite Wert für $v$ verwendet die feinere Rundung der [Bruchrechnung](../logs/calculations.txt). Die Reserve gegen .58 steigt etwa auf das 13.1-Fache. In [Region.fixed](../lean/Region.lean) genügt sogar $f\ge.09$ für $v<.5799$. Die dortige lineare Abschätzung benutzt die Tangentenungleichung $\tau Z\le\tau^2 A+B$ aus $Z^2\le4AB$, $A,B\ge0$, bei $\tau=1.13$ und das Quadrat $(\eta-.115)^2$.

### Die Richtung von F²

Bei $f>0$ sei $D=F^2/f$ nach Abspalten des äußeren Volumens. Hier bezeichnet $D$ die tatsächliche normierte Richtung, die Testform in §3 war frei. Setze $u=\operatorname{Re}\langle D,CE\rangle$ mit gleicher Volumenkonvention. Dann
$$
y^2=4\eta^2+f^2+4fu,\qquad u^2\le\eta^2 .
$$
Sei $\Pi$ die Projektion im Raum von $C$ auf $\mathbb C D\otimes\Lambda^2(\mathbb C^6)$, im reellen Fall entsprechend reell. Mit $G=\star(JF)$ gilt $\|\Pi C\|^2\ge u^2/e$, denn die äußere Volumenpaarung mit $E$ hat Norm $\sqrt e$. Schreibe $r_D=\|\Pi G\|^2/d$. Zerlege beide Faktoren der Paarung $\langle G,C\rangle$ orthogonal. Cauchy mit Gewichten $1+q,1$ für $G$ und reziproken Gewichten für $C$ gibt für jedes $q\ge0$
$$
\boxed{Z^2\le4(j+qdr_D)\left(c-\frac{q}{1+q}\frac{u^2}{e}\right).}
$$

In einer inneren orthonormalen bzw. unitären Schiefnormalbasis ist $D=s e_{12}+t e_{34}$, $s\ge t\ge0$, $s^2+t^2=1$. Verwende die normierten Zeilenmassen $\omega$ von $F$ und $\lambda$ von $J$ in den ersten beiden inneren Richtungen. Der Koeffizient von $F^2$ in $12$ ist bis auf Vorzeichen zweimal die äußere Volumenpaarung der ersten beiden Zeilen. Somit $fs\le d\omega$, $ft\le d(1-\omega)$. Der Hodge-Stern vertauscht die beiden inneren Paare. Für den $12$-Ausgang von $JF$ liefert die Normabschätzung für eine Einsform mal Dreiform mit Cauchy die Grenze $\sqrt{d\lambda\omega}$, für $34$ entsprechend $\sqrt{d(1-\lambda)(1-\omega)}$. Daher
$$
\sqrt{r_D}\le t\sqrt{\lambda\omega}+s\sqrt{(1-\lambda)(1-\omega)},\qquad
 r_D\le t^2\omega+s^2(1-\omega).
$$
Der Wechsel der Basis kann die Volumenform um eine gemeinsame Phase drehen. Die Beträge der Projektionen bleiben erhalten. Für $u$ müssen $F^2$ und $CE$ dieselbe Volumenkonvention verwenden. Die Rechnung verlangt keine gemeinsame Normalbasis von $D$ und $J$.

### Freies f und ein Intervall für Λ

Nimm $|\Lambda-.8|\le.003$ an. Angenommen $Z\ge.4253$. Aus §1 folgt $j\le J_0=1.5025d-.35f$. Die Gewichte $p=0,1$ und $.32\le2\eta+f$ erzwingen
$$
.0686=.49d\le f\le .095 .
$$
Damit ist die Normalisierung zulässig. Da $\omega\ge.49s$, gilt
$$
r_D\le.5+(2s^2-1)(.5-\omega)\le .5+3.4(s-.7)(.5-.49s)\le.543.
$$
Hier wurde zunächst $\omega$ durch $.49s$ ersetzt. Auf $1/\sqrt2\le s\le1$ ist der verbleibende zweite Faktor nichtnegativ und $2s^2-1\le3.4(s-.7)$. Die letzte quadratische Schranke und die Projektionsrechnung stehen in [Direction.lean](../lean/Direction.lean).

Für $p=.304,q=.295,T_1=1.008,T_2=1.045$ geben die beiden Tangenten
$$
\begin{aligned}
 \eta^2&\le H(f)=e(1+p)\big[c+T_1^2((1-p)J_0+2pd)-T_1\cdot.4253\big]/p,\\
 u^2&\le A(f)=e(1+q)\big[c+T_2^2(J_0+.543qd)-T_2\cdot.4253\big]/q .
\end{aligned}
$$
Somit ist $y^2\le4H(f)+3.57 f^2+4A(f)/2.57$ durch das Quadrat $(2.57f-2u)^2$. Die rechte Seite ist konvex. Ihre beiden Randwerte liegen unter .102132 und .102161, im Widerspruch zu $y^2\ge.1024$. Also $Z<.4253$. Die Bessel-Grenze bei $\Lambda\le.803$ liefert mit [Region.region](../lean/Region.lean)
$$
\boxed{v<.57997.}
$$
Dies schließt den Zielwert für diese Daten aus. Mit veränderlichem $v$ folgt daraus noch kein Widerspruch zur Schwelle $972p_2\ge91$.

## 7. Zwei Gegenproben und der nächste Kandidat

**6A scheitert.** Setze $\lambda=(2,2,1,1)/\sqrt{10}$, $F_1=0$. Wähle $X_{12}=12$, $X_{21}=-12$, die sonstigen Einträge null, $Y=\operatorname{diag}(22,22,17,17)$ und skaliere beide Matrizen mit $\sqrt{.14/1834}$. Dies ergibt reelle Formen $J,F$ mit
$$
d=.14,\quad j/d=5937/4585,\quad f=264/3275,\qquad \eta_{\rm Ziel}=(.32-f)/2=392/3275 .
$$
Die letzte Größe ist eine Vorgabe für einen noch fehlenden Block. Mit $X_0=.0965,Y_0=.0579,Z=.4256$ bestehen die Bessel-Bedingungen und die bisherige gewichtete $Z$-Familie. Der neue Test in §6 schließt diese Zahlen sogar bei freiem $j,f$ aus. Die vorstehende Matrix hat eine einfache $F^2$-Richtung.

**6B als skalares Testproblem.** Ändere $h$ und die Verteilung der Beiträge. Die Achsendaten sind gleich geblieben. Für $\xi=\sqrt{7291/27000000}$ ist das Spektrum
$$
(.726,.726,.534+\xi,.534-\xi,.505,.251,.181,.181,.181,.181).
$$
Es hat Summe 4, Quadratsumme $56/27$, obere Vierersumme $2.52$ und Abweichungsquadrat $I=100991/2700000$ für die oberen vier Achsen. Die vollständige Liste der getesteten Bedingungen steht in [Axes](../lean/Refined.lean) und [Extended](../lean/Sixth.lean).

| Variable | Wert bei 6B |
|---|---|
| $a,b,c,d,e$ | .309, .212, .254, .14, .085 |
| $U,R,h$ | .079, .006, .171 |
| $m,v,y$ | .886, .58, .32 |
| $q_C,g,P_{AE},Q_{BF}$ | 1.0405, 1.10, .3124, .3094 |
| $X_0,Y_0,Z$ | .1138, .0555, .4107 |
| $f,\eta,j/d$ | $264/3275,\ 392/3275,\ 5937/4585$ |
| $\Lambda,\rho$ | .8, .4 |
| $z,k,u_B,x_C$ | .08, 1.1108, .1055, .0885 |
| alte Zeilenvariable $r$ | .068 |
| $s,t,\omega$ | $45/53,\ 28/53,\ 1/2$ |
| $u$ und eingesetzte Obergrenze für $r_D$ | $\eta,\ 1/2$ |

Für die letzte Zeile ist $u=\eta$ nötig, weil $y=2\eta+f$ und $f>0$. Der angegebene Wert $1/2$ ist die rechte Seite der Projektionsschranke. Die volle gerichtete Familie für $q\ge0$ besteht mit diesem Wert nach Multiplikation mit $1+q$ und quadratischer Ergänzung. Ebenso gilt die gesamte frühere Stützfamilie. Die skalare Rechnung liefert
$$
W=1.223796,\qquad 58+27W=91.042492>91.
$$
[Columns.sixth](../lean/Sixth.lean) beweist die Existenz dieser Daten im beschriebenen skalaren System. Die Eingaben von [Sectors](../lean/Joint.lean) werden dort nicht als konkrete Matrizen konstruiert. Insbesondere stammen die Paarstärken in der Tabelle **nicht** aus den Beispielmatrizen von 6A. 6B ist kein Nachweis eines Zustands mit dieser Reinheit.

## 8. Das verbleibende Fenster für 6B

Eine erste Idee war $s=t=1/\sqrt2$. Sie scheitert an einer weiteren Kopplung. Die tatsächliche innere Testform $D=F^2/f$ hat Operatornorm $s$. Daher gilt für alle inneren Spaltenpaare $|\langle D,X_i\wedge Y_i\rangle|\le s\|X_i\|\|Y_i\|$. Dasselbe gilt in jedem der sechs Komplementpaare von $F_1$. Skalarprodukt mit $D$ in $F^2=2F_0F_2+F_1^2$ und Division durch $s$ erlauben in [VB.Pieces](../lean/Envelope.lean) den Ersatz von $f$ durch $f/s$. Der mittlere Kreuzterm ist dabei $|\langle D,F_1^2\rangle|/s$. Die restlichen Normen ändern sich nicht.

Damit gilt $j+\ell f/s\le M'd$ für alle alten zulässigen Stützpaare $(\ell,M')$. Bei $\Lambda=.8$ ist $(.35,1.561)$ zulässig. Das erzwingt $s>.757$. Umgekehrt überlebt $s=45/53$ diese gesamte Familie, denn der Rayleigh-Quotient der Matrix mit Diagonale $.8,1.4$ und Nebeneintrag $\ell$ am Vektor $(12,27)$ dominiert bereits $j/d+\ell f/(sd)$. Die entsprechende Ungleichung für alle $\ell\ge0$ ist in [Extra](../lean/Sixth.lean) enthalten.

In der anderen Richtung liefert §6 bei $q=.8185$
$$
r_D\ge\frac{Z^2/(4(c-q\eta^2/((1+q)e)))-j}{qd}>.4838041 .
$$
Wegen $\omega\ge (528/917)s$ gilt $r_D\le s^2-(2s^2-1)(528/917)s$. Die rechte Seite liegt bei $.911$ unter $.48380401$ und fällt danach. [Window.lean](../lean/Window.lean) prüft den Widerspruch mit rationalen Koeffizienten, einschließlich des sehr kleinen Abstands. Es bleibt
$$
\boxed{.757<s<.911,\qquad r_D>.4838041 .}
$$

**Nächste falsifizierbare Frage.** Können dieselben $J,F$ bei $\Lambda=.8$, vorgegebenem $j/d,f/d$ und freiem $s$ in diesem Fenster den geforderten Wert $r_D$ erreichen? Gleichheit in der Projektion auf die Richtung von $D$ würde Bedingungen an beide inneren Zeilenpaare stellen. Vielversprechend erscheint die gemeinsame Auswertung der Spaltenverluste von §4 und der Zeilenprojektion von §6 mit derselben schiefsymmetrischen Matrix. Ein Ausschluss nur des Zahlenpaars $(45/53,28/53)$ würde das Fenster noch nicht schließen.
