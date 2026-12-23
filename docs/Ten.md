# Die zehnte Bedingung für reelle Vierformen in zehn Dimensionen

> Nachtrag zur [elften Bedingung](Eleven.md) · Das damalige Spektrum mit $H=0.126$ ist ausgeschlossen. Die [neue Herausforderung](Cloud_Eleven.md) verwendet $H=0.216$. Der folgende Text dokumentiert die frühere Rechnung.

**19. Dezember 2026** · Basis `5837aa9` · [Vorige Rechnung](Nine.md) · [Übergabe an Maatis Cloud](Cloud_Ten.md) · [Geprüfte Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt)

## Ergebnis und Geltungsbereich

Das Beispiel hat $v=1,\ \lambda=3,\ a=0.08355109347883612,\ b=0.14786264428575807$. Für eine beliebige reelle Vierform $X$ schreiben wir $n=N(X)=\|X\|^2$, $W=\|X\wedge X\|^2$, $D=4n^2-\mathrm{tr}(T^2)$, $P=2D-W$ und $C=\mathrm{tr}(Q^3)$ mit ungeordneten Paaren. Es gilt

$$
\widehat V_K=3(n-1)^2+aP+bC+KC^2,\qquad
K_{\mathrm{eff}}(n)=\frac{9\kappa}{8(36+\kappa n)}\quad(M=6,\ g=3).
$$

| Modell | Bisher hinreichend | Jetzt in Lean bewiesen | Grundmenge |
|---|---:|---:|---|
| Konstantes $K$ | $K\ge0.038$ | **$K\ge0.0355$** | genau die einfache Einheitsbahn |
| Zwei Felder | $\kappa\ge1.256$ | **$\kappa\ge1.17$** | genau diese Bahn mit schwerem Feld null |

Die [globalen Sätze](../MAATSO10/TenResult.lean) `MAAT.Benchmark.Ten.constant` und `two_field` betreffen alle 210 reellen Komponenten. Für die Schwelle gilt

$$
0.76453729957994237228 < \kappa_{\mathrm{C}}\le\kappa_*<1.17.
$$

Die optimalen globalen Konstanten und die Gleichheit mit der [Cayley-Schwelle](KappaStar.md) bleiben offen. Die ursprüngliche Fassung des Papers und die negative Prognose für die starke Kopplung bleiben unverändert.

## 1. Was die Skalierung voraussetzt

Für eine global nächste einfache Einheitsvierform $e$ sei $r=\langle X,e\rangle$, $R=r^2$, $Z=X-re$ und $q=n-R$. Im angepassten Rahmen ist $e=e_{1234}$. Die Orthogonalität zum Radius und zu allen Drehtangenten entfernt die Sektoren mit vier und drei inneren Indizes. Setze $s_j=\|Z_j\|^2$ für $j=0,1,2$ innere Indizes. Dann $q=s_0+s_1+s_2$. Für die beiden Polynome genügt diese Normalität. Das Maximum wird für die zusätzlichen Spektralschranken benötigt.

**Gegenprobe.** Eine beliebige Projektion genügt nicht. Für $e=e_{1234}, X=e_{1234}+e_{1235}$ gilt $R=q=1$, obwohl $X$ einfach ist und $D=W=0$. Der Halbtest würde $0\le-39$ verlangen. Dieser Rest ist eine Drehtangente. Für $X_t=tr e+Z$ muss $e$ dagegen bei keinem weiteren $t$ optimal sein.

Die [fünf skalaren Beweise](../MAATSO10/CloudTenth.lean) aus `MAAT_Tenth.zip` sind bis auf die ins Audit verschobenen fünf `#print axioms`-Zeilen unverändert. SHA-256 des Eingabearchivs ist `586f9745fb667f55f18dba2e54ecff4e0873633be2b9954b9ba88283377516bc`. Die Skalierungsgleichungen folgen in [SimpleScale](../MAATSO10/SimpleScale.lean) für **alle reellen** $t$ aus der Sektorzerlegung und der Kombination von $P$ und $D$. Mit $\beta=(W+4Rs_0-W(Z))/4$ gilt

$$
D_t=D-(1-t^2)R(4q+4s_0+2s_1),\quad
W_t=W-4(1-t)\beta+4(1-t)^2Rs_0.
$$

Diese Definition von $\beta$ stimmt durch Ausmultiplizieren mit $\langle X\wedge X,re\wedge Z_0\rangle$ überein. Lean verwendet die skalare Definition und beweist $\beta^2\le WRs_0$ aus der Nichtnegativität des quadratischen Polynoms. `scale_nearest` transportiert beide Identitäten auf die ursprüngliche Gerade im Feldraum. Der Rest in `Tenth.gram` ist genau $16W_{(t-3)/4}$. Damit ist

$$
\begin{aligned}
3\big[(7-t)(D-4(1-t^2)Rq)-4(1+t)W\big]
={}&(7-t)(3D_t-4W_t)\\
&+16(1-t)W_{(t-3)/4}+6(7-t)(1-t^2)Rs_1 .
\end{aligned}
$$

Für $-1\le t\le1$ sind alle drei Summanden nichtnegativ. `cloud_all` benötigt nur die globale Bestapproximation von $X$. Bei $t=1/2$ folgt $12W\le13(D-3Rq)$. Für das frühere Tupel $n=1,r=0.56,D=19/12$ liefert dies $W\le57133063/56250000<7/6$. Der Widerspruch hängt weder vom Spektrum noch von $C$ ab.

## 2. Analytisch beste Skalierung und Gleichheit

Die [Optimierung](../MAATSO10/ScaleOptimum.lean) bezieht sich auf die ganze letzte Ungleichungsfamilie nach Weglassen der Restterme. Setze $A=Rq$. Der Test bei null und $W\ge0$ liefern $D\ge4A$.

- Falls $D\ge12A$, genügt der Test $t=1$, also $4W\le3D$. Das schließt $A=0$ ein.
- Falls $A>0$ und $4A\le D\le12A$, hat $D=A(4-s)(1+s)^2$ genau eine Lösung $s\in[0,1]$. Alle Tests zusammen sind äquivalent zu $W\le As(7-s)^2/4$.

Setzt man im zweiten Fall diesen oberen Wert für $W$ ein, bleibt rechts minus links exakt $4A(t-s)^2(7-2s-t)$. Die Formel enthält keine Division durch $1+t$. Die [alten Daten](../MAATSO10/NinthNext.lean) ergeben $s\in[0.43677138,0.43677139]$. Der rationale Test $t=0.4368$ liefert $W<1.012470966$, $P>2.15419570$ und bei $|C|=2$ bereits $\widehat V_{0.03}>0.004260117$.

[ScaleEquality](../MAATSO10/ScaleEquality.lean) beweist für $-1<t<1$ die Äquivalenz der Gleichheit mit $4W_t=3D_t$, $W_{(t-3)/4}=0$ und $Rs_1=0$. Die beiden nichtnegativen Polynome haben an ihren Nullstellen verschwindenden linearen Term. Daraus folgen $Rs_0=tRq$, $W=At(7-t)^2/4$ und $D=A(4-t)(1+t)^2$. [TenRigidity](../MAATSO10/TenRigidity.lean) liefert zusätzlich

$$
Rs_2=(1-t)Rq,\quad R|z|\le(1-t)Rq,\quad D(Z)=t(3-t)(1+t)Rq\le\tfrac{12}{5}q^2 .
$$

Hier ist $z$ die [orientierte Projektion](Nine.md) der siebten Bedingung. Bei $R>0$ erzwingt Gleichheit im Halbtest $s_0=s_2=q/2$, $s_1=0$, $|z|\le q/2$ sowie $X_{-5/8}\wedge X_{-5/8}=0$. Die Realisierbarkeit eines nichttrivialen Gleichheitsfalls bleibt offen.

## 3. Unabhängige Skalierung dreier Eigenachsen

[Die zweite Rechnung](../MAATSO10/Tenth.lean) verwendet drei Eigenachsen von $T$ und die Summe $S_3$ ihrer Besetzungen. Jede der drei Achsen wird mit $u$ multipliziert. Eine Komponente mit $j$ dieser Indizes erhält den Faktor $u^j$. [Dilate](../MAATSO10/Dilate.lean) beweist die Verträglichkeit mit dem äußeren Quadrat und $W\le9n^2/5$. Für $|u|\le1$ sinkt das äußere Normquadrat höchstens bis zum Faktor $u^6$. Der Anteil mit allen drei Indizes ist durch $R$ beschränkt, da die Kontraktion mit diesen drei Achsen eine einfache Ergänzungsrichtung liefert. Daraus folgen

$$
H=2n-(1-u^4)S_3+(1-3u^4+2u^6)R\ge0,\qquad 20u^6W\le9H^2 .
$$

Bei $u=1/2$ folgt $320W\le9(64n-30S_3+27R)^2$. Für das alte Spektrum mit $S_3=2.25$ ist damit $W\le0.693930258$. Dies setzt das zusätzliche Spektrum voraus. Die beiden Skalierungen prüfen verschiedene Informationen desselben Feldes.

## 4. Vom Spektrum zur Energie

Die vier [rationalen Zertifikate](../MAATSO10/TenProducts.lean) kombinieren Produkte nichtnegativer Abstände mit den Achsenbedingungen. Die Intervalle sind für $n>0$ in $R/n$ angegeben. In Lean werden sie ohne Division verwendet.

| Bereich | Tests an $X_t$ | Weitere Skalierung |
|---|---|---|
| $[0,0.22]$ | $3/4$ | $u=2/3$ und Löschung der letzten Achse |
| $[0.22,0.265]$ | $1/2$ | $u=2/3$ |
| $[0.265,0.31]$ | $1/4,1/2$ | Summen über die letzten vier bzw. drei Achsen |
| $[0.31,0.43]$ | $1/4$ | dieselben Achsensummen |

Bei der Suche wurden die Gewichte numerisch ausgewählt und anschließend rational rekonstruiert. Jede Identität wird in Lean durch `linear_combination` geprüft. Die [unabhängige Kontrolle](../tools/check_tenth.py) prüft pro Intervall 66 quadratische Koeffizienten und den Koeffizienten von $W$. Die Aussage `ten_nearest` lautet

$$
R\le0.43n\quad\Longrightarrow\quad P\ge1.945n^2 .
$$

Die quadratische Ergänzung in $C$ liefert $3(n-1)^2+aP-b^2 L$, mit $L=1/(4\cdot0.0355)$ bzw. $8/1.17+2n/9$. Setzt man die neue Untergrenze ein, sind die Minima der beiden Quadrate in $n$ positiv. Bei nichtpositiver Energie muss daher $R>0.43n$ gelten. Aus $8R(n-R)\le P<1.945n^2$ folgt $R\ge0.58n$ und mit dem radialen Term $r>0.70$.

Die Restfeldschranke $14C(Z)^2\le85qD(Z)$ und $5D(Z)\le12q^2$ geben mit $d=\sqrt q$ die verbesserte Abschätzung $|C|\le3rd^2+3.85d^3$. Für $P>0$ bliebe bei nichtpositiver Energie $n\le1.25$ und ein effektiver Koeffizient von mindestens $0.035$. [TenCost](../MAATSO10/TenCost.lean) schließt diesen Bereich mit rationalen quadratischen Ergänzungen aus. Der Fall $P=0$ verwendet den schon geprüften Bahnsatz. Die Zusatzbedingung in Abschnitt 6 wird in keinem globalen Beweis verwendet.

## 5. Der offene Fall bei K = 0,03

[Window.necessary](../MAATSO10/TenWindow.lean) beweist für jede Vierform außerhalb der gewünschten Bahn mit $\widehat V_{0.03}\le0$ und jede global nächste einfache Einheitsform gleichzeitig

$$
0.75<n<1.25,\qquad P<2.322n^2,\qquad r<0.84 .
$$

Hier steht $r$ in der ursprünglichen Feldnorm. Die nächsten beiden **skalaren** Beispiele sind zuerst bei $n=1$ angegeben. Ihre negative Energie entsteht erst nach der gemeinsamen Skalierung der Feldamplitude mit $L=39/40$. Dabei skalieren $r$ mit $L$, $n,s_j,z,\tau_i$ mit $L^2$, $C$ mit $L^3$ und $D,P,W,W_Z,w_i,\beta$ mit $L^4$. Die $\tau_i$ sind geordnete Eigenwerte von $T$, die $w_i$ die achsenweisen Massen des äußeren Quadrats. Eine Hochzahl in Klammern gibt die Wiederholungszahl an.

| Daten | [A · Trial](../MAATSO10/TenTrial.lean) | [B · Further](../MAATSO10/TenFurther.lean) |
|---|---:|---:|
| $r,z,C$ | $0.555,0.57,-2.4$ | $0.543,0.56,-2.38$ |
| $D,W,P$ | $1.609442,0.95,2.268884$ | $1.486152,0.71,2.262304$ |
| $s_0,s_1,s_2$ | $0.11,0.005,0.576975$ | $0.032,0.004,0.669151$ |
| $W_Z,\beta$ | $0.37,0.17888275$ | $0.434,0.078435168$ |
| $\tau$ | $0.722^{(4)},0.33^{(2)},0.276,0.086,0.045^{(2)}$ | $0.858^{(2)},0.504^{(4)},0.142,0.042^{(3)}$ |
| $w$ | $0.947^{(7)},0.461,0.255^{(2)}$ | $0.709^{(7)},0.239^{(3)}$ |
| $\widehat V_{0.03}$ bei $N=1521/1600$ | $-0.001844162725\ldots$ | $-0.002063830104\ldots$ |

Beide bestehen mit jeweils **festen** Sektoren die früheren skalaren Bedingungen, die Achsenprofile und Löschtests, $0<W_t<3D_t/4$ für alle $t\in\mathbb R$, die Familie für $-1\le t\le1$ und die Dreiachsenschranke für alle $u$ mit der größten Dreiersumme. Die Polynome werden durch Quadratergänzung geprüft. Für die Dreiachsenschranke ist die größte Dreiersumme im geometrischen Bereich $|u|\le1$ der ungünstigste Fall. Eine freie Nachwahl von Sektoren je Testpunkt findet nicht statt. Keine dieser Aussagen konstruiert eine Vierform.

## 6. Noch ein Test aus der Lücke im Spektrum

**Beweisstatus.** Die Herleitung der folgenden Blockabschätzung ist eine mathematische Rechnung zur Prüfung. Ihre Verbindung mit dem Vierformmodell steht in Lean noch aus. [TenGap](../MAATSO10/TenGap.lean) prüft den skalaren Ausschluss **unter** dieser Zusatzannahme. [Further.gaps](../MAATSO10/TenFurther.lean) prüft die neun benachbarten Eigenwertpaare von Beispiel B. Diese Trennung ist wesentlich.

Zerlege den Grundraum in die vier inneren und sechs äußeren Achsen und schreibe $T=\left(\begin{smallmatrix}A&B\\B^T&F\end{smallmatrix}\right)$. Sei $(l,h)$ ein offenes Intervall ohne Eigenwert von $T$ und $m=\mathrm{tr}(A)/4=R+s_2/2+s_1/4$. Dann gilt die notwendige Bedingung

$$
4(h-m)(m-l)
\le s_2^2-z^2+s_1(s_2+s_1)+2s_1(s_0+3s_2).
\qquad\text{(G)}
$$

1. Der Operator $(T-lI)(T-hI)$ ist positiv semidefinit. Die Spur seines inneren Blocks ergibt $4(h-m)(m-l)\le\|A-mI\|_F^2+\|B\|_F^2$. Eine gemeinsame Diagonalisierung von $A$ und $T$ ist dabei unnötig.
2. Diagonalisiere allein $A$ im inneren Viererraum. Für jede dieser Achsen $i$ setze $u_i=\|\iota_i Z_2\|^2$, $v_i=\|\iota_i Z_1\|^2$. Wegen verschiedener innerer Grade ist $A_{ii}=R+u_i+v_i$, $\sum u_i=2s_2$, $\sum v_i=s_1$. Schreibe $Z_2$ nach äußeren Paaren als Familie innerer Zweiformen $\alpha_j$. Dann ist $|z|=|\sum_j\langle *_4\alpha_j,\alpha_j\rangle|$ nach der Normierung aus [Abschnitt 2 des vorigen Berichts](Nine.md). Der Hodge-Stern vertauscht für jedes $i$ die inneren Paare mit bzw. ohne $i$. Cauchy-Schwarz gibt $|z|\le2\sqrt{u_i(s_2-u_i)}$, also $4(u_i-s_2/2)^2\le s_2^2-z^2$.
3. Der Mittelwert $m$ minimiert den quadratischen Abstand zum skalaren Block. Zentriert man stattdessen bei $R+s_2/2$, liefern $2(u_i-s_2/2)v_i\le s_2v_i$ und $\sum v_i^2\le s_1^2$ die ersten beiden Terme der rechten Seite von (G).
4. Für den gemischten Block bleiben nur die Paarungen von innerer Kontraktion an $Z_1$ mit äußerer an $Z_0$ und von innerer an $Z_2$ mit äußerer an $Z_1$. Die Kontraktionsabbildung $x\mapsto\iota_x U$ hat Operatornorm höchstens $\|U\|$, wie man in einer Basis mit erster Achse $x/\|x\|$ sieht. Die quadrierten Frobeniusnormen der beiden Kontraktionsabbildungen von $Z_1$ sind $s_1$ und $3s_1$. Somit ist $\|B\|_F\le\sqrt{s_0s_1}+\sqrt{3s_2s_1}$, was nach Quadrieren den letzten Term von (G) liefert.

Bei A und $(l,h)=(0.33,0.722)$ ist die rechte Seite um $82996239/800000000$ zu klein. Auch eine andere Wahl der verborgenen Massen rettet diese äußeren Daten nicht, sofern (G) gilt. Aus $W_{-2}\ge0$ und $4W_{0.35}\le3D_{0.35}$ folgt $s_0\ge0.091+0.375s_1$, daher $s_2+1.375s_1\le0.601$. Zusammen mit $s_2\ge0.57$ folgt $s_1\le0.023$. Der [bedingte Lean-Beweis](../MAATSO10/TenGap.lean) schließt dann (G) aus. Der negative Parameter $-2$ verwendet ausschließlich die Nichtnegativität des Normquadrats.

B besteht (G) mit einem kleinsten Abstand von $19043406801/500000000000$. Seine skalare Energie wechselt erst bei $K\simeq0.03042412350$ bzw. $\kappa\simeq0.99926135$ das Vorzeichen. Das sind Grenzen für den Informationsgehalt dieser Tests. Sie liefern keine unteren Schranken für die physikalischen Schwellen. Die nächste Frage ist, ob ein einziger Achsenrahmen gleichzeitig das Spektrum, die äußeren Massen, die Sektoren und die kubische Kopplung von B realisieren kann.

## 7. Kontrollen und Reproduktion

- Die Originaldatei `Tenth.lean` und die mitgelieferten 102 Normalzerlegungen an je sieben Skalen wurden lokal erneut ausgeführt. Die 714 exakten Kontrollen stimmten mit dem mitgelieferten Zahlenprotokoll überein. Das Archiv enthält die fünf integrierten Sätze und einen [separaten Test](../tools/check_tenth.py) mit 72 Koordinatenrechnungen, zwölf Blockkontrollen, der verbotenen Tangentenprojektion und den rationalen Zertifikaten. [Ergebnisse](../logs/tenth.txt)
- Für die [explorative Suche](../tools/try_tenth.py) wurden nach Wahl der beiden Beispiele je 24 Restfelder mit vorgegebenen Sektoren und vorgegebenem $z$ erzeugt. Die Anpassung minimiert die Summe der quadratischen Fehler in Spektrum, $P,C,W_Z$. Sie erzwingt keine globale Bestapproximation. Bei 4 bzw. 14 Versuchen meldete der Optimierer zunächst keinen Erfolg. Die Nachläufe beendeten diese 18 Fälle regulär. Die besten Fehlerquadratsummen blieben rund 0,632 bzw. 0,584. Das liefert keinen Ausschlussbeweis.
- Die 48 ursprünglichen Endpunkte wurden mit Amplitude $39/40$ als Starts für je zwei freie Minimierungen in allen 210 Koordinaten verwendet. Bei $K=0.03$ und $0.0355$ fiel kein Wert unter $-10^{-9}$. Der Kontrollstart auf der negativen Cayley-Richtung ergab bei $K=0.022$ ungefähr $-0.011987208$. [Suchprotokoll](../logs/tenth_search.txt)
- Zwei lokale Builds mit getrennten Ausgabeverzeichnissen und gemeinsamer Lean-4.24.0-Werkzeugkette verwenden die zuvor gebauten 168 unveränderten Module und ergänzen 14 weitere. [Buildbericht](../logs/primary.txt). Die [Prüfung der 614 Axiomenabfragen](../tools/check_audit.py) gestattet nur `propext`, `Classical.choice` und `Quot.sound`. Ein unabhängiger Nachbau durch Dritte steht aus.

```sh
python3 -B tools/check_tenth.py
python3 -B tools/try_tenth.py
```

Der erste Test benötigt nur die Python-Standardbibliothek. Die Suche benötigt zusätzlich NumPy und SciPy. Für ein vollständiges Übersetzen der Lean-Quellen siehe [Bauanleitung](../README.de.md).
