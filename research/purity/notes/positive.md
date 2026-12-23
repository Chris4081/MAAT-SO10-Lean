# Positive Beiträge vom inneren Grad drei

Christof Krieg · MAAT · 21. Dezember 2026 · Mit Unterstützung von ChatGPT und Codex

[Deutsche Lesehilfe und Prüfanleitung](../README.de.md) · Analytischer Entwurf mit skalaren Lean-Beweisen. Endliche Dezimalzahlen in den Beweisschritten sind rational, sofern sie nicht als Näherungen gekennzeichnet sind. Die Kandidatennummern und offenen Fragen beziehen sich auf den jeweiligen Rechenstand.

## 1. Ergebnis und Voraussetzungen

Für eine normierte reine Vierform in zehn reellen oder komplexen Dimensionen gelte $p_1=7/54$. Die beiden reduzierten Dichtematrizen haben Spur eins. Setze $T=4\gamma_1$, $S=\mathrm{tr}(T^2)=56/27$, $W=\|X\wedge X\|^2$. Wir benutzen $972p_2=58+27W$ aus [der Vorarbeit](projections.md), §1. Alle Basismonomiale in aufsteigender Reihenfolge haben Norm eins. Nebeneinanderschreiben bedeutet Keilprodukt. Durch Komplexifizierung gelten die oberen Schranken auch für reelle Daten.

Die hier hergeleiteten Schranken sind
$$
\boxed{W-v^2+\frac{v^2}{320}\le\frac{31}{27}},
\qquad
\boxed{89\le \max 972p_2 < 91.60}.
$$
Die erste ist eine Verschärfung der Defektbilanz. Die zweite verwendet zusätzlich eine gemeinsame Spektralabschätzung. Die Beweise kombinieren analytische Geometrie, rationale Intervallarithmetik und formal geprüfte Teilargumente. Der Übergang vom vollständigen Vierformraum zu sämtlichen Voraussetzungen in Lean bleibt offen. Der untere Wert wird von der bekannten Paarform erreicht. Die Frage nach $91$ und das vermutete Maximum $89$ bleiben offen.

**Aufteilung.** Die ersten vier natürlichen Orbitale von $T$ bilden den inneren Raum, die übrigen sechs den äußeren. Bei Gleichstand ist jede geordnete Wahl zulässig. Es seien $t_1\ge\ldots\ge t_{10}=j$ die Besetzungen, $L=\sum_{i\le4}t_i$, $\delta=8/3-L$. Zerlege $X=A+B+C+F+E$ nach innerem Grad $4,3,2,1,0$ mit Normquadraten $a,b,c,d,e$. Dann
$$
a+b+c+d+e=1,\quad 4a+3b+2c+d=L,\quad
b+2c+3d+4e=4/3+\delta .
$$
Die drei orthogonalen Ausgänge von $X^2$ haben die Normen
$$
m=\|2AE+C^2+2BF\|,\quad v=\|2BE+2CF\|,\quad y=\|2CE+F^2\|.
$$
Wir schreiben $W_0=m^2+y^2=W-v^2$, $T_0=31/27$, $o=b+d$, $n=c+e$, $N=n+o$ und $f=\|F^2\|$. Insbesondere ist $o$ eine Masse und $v$ eine Norm. Die Identität $v=0$ lässt Auslöschung bei $o>0$ zu.

[VZero21](zero.md), §§1–3, liefert $\delta\ge0$, die gesamte Varianz innerhalb beider Blöcke $t^2=8\delta/9-5\delta^2/12$, die Löschschranke $v^2+2y^2\le(4-L)^2/4$ und $L>2.36$ unter $W\ge T_0$. Die Löschung benutzt eine Basis mit gleicher Diagonale $L/4$ innerhalb des Viererraums. Die Summe der vier gelöschten Normquadrate zählt den Grad drei einmal und den Grad zwei zweimal. Beim Übergang zu dieser Basis bleiben die drei Blocknormen fest.

## 2. Zwei Zweiergruppen über den komplexen Zahlen

Für die vier äußeren Dreiformzeilen $F_i$ von $F$ ist $Q_{ij}=[F_iF_j]_{\mathrm{vol}_6}$ **komplex bilinear** und schiefsymmetrisch. Ein unitärer Basiswechsel auf dem Zeilenraum wirkt durch Kongruenz $U^{\mathsf T}QU$. Die adjungierte Matrix an der ersten Stelle wäre hier falsch.

Es gibt eine Orthonormalbasis, in der nur die Paare 12 und 34 übrig bleiben. Schreibe $Q(x,y)=\langle Tx,y\rangle$ mit antilinearem $T$ und Skalarprodukt linear im zweiten Argument. Dann ist $T^2$ selbstadjungiert, denn $\langle T^2x,y\rangle=-\langle Ty,Tx\rangle$. Für $T\ne0$ gibt es in einer orthonormalen Eigenbasis von $T^2$ ein $x$ mit $Tx\ne0$. Der Vektor $Tx/\|Tx\|$ ist orthogonal zu $x$. Beide werden durch $T$ in ihre Ebene abgebildet. Ergänzen zur Orthonormalbasis liefert die gewünschte Form. Für $T=0$ genügt jede Basis. Dies ist in [Frame.lean](../lean/Frame.lean) bewiesen. Die Basis hängt nur von $F$ ab.

Für jede gemischte Einheitszweiform $J$ zerlege nun $F,J$ nach diesen Ebenen, mit Massen $d_1,d_2$ und $j_1,j_2$. Es gilt $d_1+d_2=d$, $j_1+j_2=1$ und
$$
f^2=4(|Q_{12}|^2+|Q_{34}|^2)\le d_1^2+d_2^2.
$$
Hier wurde das bilineare komplementäre Produkt zweier Dreiformen nach Cauchy abgeschätzt. Für $J_iF_i$ addieren sich zwei Beiträge in derselben inneren Zweiformrichtung. Dreieck und Cauchy ergeben $\|J_iF_i\|\le\sqrt{j_i d_i}$. Bei $J_iF_k$ mit $i\ne k$ sind die vier Ausgänge orthogonal, also $\|J_iF_k\|\le\sqrt{j_i d_k}$. In beiden Fällen genügt $\|u\wedge\alpha\|\le\|u\|\|\alpha\|$ für eine Einform $u$, unmittelbar durch Basiswahl. Bei der Summe der zwei Kreuzprodukte ist die relative Phase frei. Deshalb
$$
\begin{aligned}
 \|JF\|^2 &\le j_1d_1+j_2d_2+
       (\sqrt{j_1d_2}+\sqrt{j_2d_1})^2\\
 &\le d+\sqrt{d_1d_2}
 \le d+\min\left(\frac d2,\sqrt{\frac{d^2-f^2}{2}}\right).
\end{aligned}
$$
Komplementäre Dualität mit dem **antilinearen** Hodge-Stern liefert $\|CF\|=\sup_{\|J\|=1}|[CJF]_{\mathrm{vol}_{10}}|$. Da $CF$ Grad $(3,5)$ hat, genügen gemischte $J$. Somit
$$
\boxed{\|CF\|^2\le c\left(d+\min\left(\frac d2,\sqrt{\frac{d^2-f^2}{2}}\right)\right).}
$$
Das schärft den Faktor $3/2$ genau für $f^2>d^2/2$ bei $c,d>0$. [Rows.lean](../lean/Rows.lean) addiert die sechs inneren Ausgänge einzeln. [Bridge.lean](../lean/Bridge.lean), rows_frame, verbindet die Basiswahl mit dieser Rechnung für alle Testzeilen in derselben Basis. Der Zeuge $r$ darf vom Test abhängen. Er erfüllt $0\le 2r\le d$, $2r^2+f^2\le d^2$ und $\|JF\|^2\le d+r$. Für die gemeinsame Abschätzung kann man den maximierenden Test von $CF$ nehmen. Bei Nullprodukten sind keine Divisionen erforderlich.

**Scharfe Endpunkte.** Im Folgenden sind $e_{ij}$ Basismonomiale und $e_{9,10}=e_9e_{10}$. Setze jeweils $C=\star(JF)/\|JF\|$. Für $J=(e_{15}+e_{26}+e_{37}+e_{48})/2$, $F=Je_{9,10}$ ist $d=1$, $f=0$ und $\|JF\|^2=6/4$, da sechs orthogonale Monome mit Betrag $1/2$ auftreten. Für $J=(e_{15}+e_{26})/\sqrt2$, $F=J(e_{78}+e_{9,10})/\sqrt2$ gilt $d=f=\|JF\|=1$. In beiden Fällen ist $\|CF\|\ge\|JF\|$ durch den gewählten Test. Die obere Schranke gibt jeweils Gleichheit. Die Beispiele prüfen die Konstante als Produktungleichung, ohne die Nebenbedingung an $p_1$ zu fordern.

## 3. Gemeinsame Projektion und eine zusätzliche Spektralbedingung

Sei $H$ die normierte äußere Vierform aus dem Ausgang von Grad vier, nach Abspaltung des inneren Volumens, bei $m=0$ beliebig normiert. Setze $U=|\langle H,E\rangle|^2$, $R=e-U$. Die vier äußeren Einformzeilen von $B$ heißen $B_i$, indiziert durch die jeweils fehlende innere Achse. Setze $h=\sum_i\|\iota_{B_i}H\|^2$ mit adjungierter Kontraktion. Ist $z$ die kleinste quadrierte Paarstärke von $\star H$, so gilt $0\le h\le(1-z)b$ durch die Komplementidentität. Ferner $|\langle H,BF\rangle|^2\le dh$ durch Cauchy, also $h\ge(1-z)P/d$ für $d>0$ mit dem $P$ aus VZero21. Aus $\|B_i H\|^2+\|\iota_{B_i}H\|^2=\|B_i\|^2$ und der Aufteilung von $E$ in die Projektion und den Rest folgt die zweite Zeile unten.

Mit $q=|\langle H,C^2\rangle|/c$ und $g=\|CF\|/\sqrt{cd}$, bei Nullnenner jeweils null, folgt gleichzeitig
$$
\begin{aligned}
 m&\le 2\sqrt{aU}+2\sqrt{dh}+qc,\\
 v&\le 2\min\{\sqrt{be},\sqrt{(b-h)U}+\sqrt{bR}\}+2g\sqrt{cd},\\
 y&\le2\|CE\|+f,\qquad \|CE\|^2\le ce,\\
 g^2&\le3/2,\qquad cdg^2\le c(d+r),\qquad 2r^2+f^2\le d^2 .
\end{aligned}
$$
Die Bedingung für $CE$ folgt zeilenweise durch das komplementäre Produkt in Dimension sechs. Die gemeinsame Variable $h$ verhindert, dass die Beiträge von $BF$ und $BE$ unabhängig maximiert werden.

### 3.1 Ein weiterer Verlust bei großem q

Es gilt zusätzlich
$$
q\le1\quad\text{oder}\quad
 \exists w\ge0:\qquad q^2+\tfrac23w^2\le\tfrac43,\qquad
 g^2\le\tfrac12+w+\tfrac12w^2. \qquad\text{(1)}
$$
Insbesondere erzwingt $q=2/\sqrt3$ schon $g^2\le1/2$. Für die Herleitung reichen normierte $C,F$ aus. Ist $d=0$ und $q>1$, ergibt die unten bewiesene Schranke $q^2\le4/3$ die Aussage mit $w=0$.

**Spektrum der äußeren Paarung.** Wähle eine unitäre Basis mit den drei nichtnegativen Paarstärken $\alpha_1,\alpha_2,\alpha_3$ von $\star H$, deren Quadratsumme eins ist. Dies folgt durch wiederholte Wahl einer invarianten Zweiebene wie in §2. Eine gemeinsame Volumenphase kann in die Paarung aufgenommen werden. Auf den drei einfachen Paaren hat die symmetrische Bilinearform $(D,D')\mapsto\langle H,DD'\rangle$ die Matrix
$$
\begin{pmatrix}0&\alpha_3&\alpha_2\\\alpha_3&0&\alpha_1\\\alpha_2&\alpha_1&0\end{pmatrix}.
$$
Auf den zwölf übrigen Basisvektoren paart sie komplementäre gemischte Indizes mit Beträgen $\alpha_i$. Die drei Eigenwerte des angezeigten Blocks sind $k,-t',-(k-t')$ mit $k\ge t'\ge k/2$, nach Spur null, nichtnegativer Determinante und positiver Spurnorm des Quadrats. Die zweidimensionalen Hauptblöcke geben $t'\ge\max\alpha_i$. Die Spur des Quadrats liefert $k^2-kt'+t'^2=1$, daher $k\ge1$ und $(k+t')^2=4-3(k-t')^2\le4$. Für $k=1$ ist bereits $q\le1$. Für $k>1$ ist die führende äußere Richtung $\eta$ einfach.

**Warum der reelle Eigenraum wichtig ist.** Drehe die Phase von $C$ so, dass $\langle H,C^2\rangle$ reell nichtnegativ ist. Die Norm von $CF$ bleibt dabei fest. Betrachte die reelle quadratische Form $\mathrm{Re}\langle H,C^2\rangle$ auf dem reell aufgefassten komplexen Raum. Die innere Paarung auf Zweiformen in vier Dimensionen ist symmetrisch unitär. Für jedes komplementäre Paar mit passend orientiertem Vorzeichen bilden die normierte Summe und die mit $i$ multiplizierte normierte Differenz eine unitäre Basis, die diese Paarung zur Einheitsmatrix macht. Zusammen mit der äußeren Diagonalisierung sind die reellen Eigenwerte jeweils die beiden Vorzeichen der Beträge der äußeren Eigenwerte, mit innerer Vielfachheit.

Im positiven obersten Eigenraum ist jeder Einheitsvektor von der Form $\xi\otimes\eta$ mit $\|\xi^2\|=1$. Denn die inneren Koordinaten in der soeben gewählten Basis sind bis zur gemeinsamen Phase reell. Die beiden inneren Paarstärken von $\xi$ haben Quadratsumme und doppeltes Produkt eins, also beide Wert $1/\sqrt2$. Die Multiplikation einer inneren Einform mit $\xi$ hat deshalb Operatornorm $1/\sqrt2$. Äußerlich gilt $\|\eta F_i\|\le\|F_i\|$ durch Testen gegen komplementäre Einformen und $\|u\eta\|\le\|u\|$. Somit hat $D\mapsto DF$ auf diesem **reellen** Eigenraum Norm höchstens $1/\sqrt2$. Die gleiche Begründung wäre für die komplexe lineare Hülle unzulässig.

**Zusammenführen.** Für $g>0$ sei $\ell(D)=\mathrm{Re}\langle CF/g,DF\rangle$ in der Normierung $c=d=1$, sonst wähle das Nullfunktional. Zerlege den reellen Rieszvektor orthogonal in die oberste Komponente und den Rest mit Normen $x,x'$. Dann $x^2\le1/2$ und $x^2+x'^2\le3/2$ nach §2. Für den obersten Massenanteil $s$ des normierten $C$ gilt
$$
q\le ks+t'(1-s),\qquad g\le\sqrt{s}\,x+\sqrt{1-s}\,x'.
$$
Bei $q>1$ muss $s>1/2$ sein. Die duale quadratische Form zu $k^2-kt'+t'^2$ liefert $q^2\le4(1-s+s^2)/3$. Setze $w=\sqrt{2s(1-s)}$. Wegen $x^2x'^2\le x^2(3/2-x^2)\le1/2$ gilt
$$
g^2\le(1-s)\tfrac32+(2s-1)\tfrac12+w
 =1-s/2+w\le1/2+w+w^2/2.
$$
Das beweist (1). [Spectral.lean](../lean/Spectral.lean) prüft den letzten skalaren Schritt und beschreibt die gemeinsame Bedingung Coupled. Die Herleitung des reellen Eigenraums ist analytisch.

**Gegenprobe zur Phasenwahl.** Setze $\eta=(e_{56}+e_{78}+e_{9,10})/\sqrt3$ und $F=e_1e_6(e_{78}+e_{9,10})/\sqrt2$. Dann trägt das äußere Produkt den Faktor $\sqrt{2/3}$. Auf dem reellen oberen Raum gilt daher $\|DF\|^2=1/3$ für Einheitsvektoren. In der komplexen Hülle ist aber $D=e_{23}\eta$ zulässig und ergibt $2/3>1/2$. Dies widerlegt genau die Version des Arguments, die die positive reelle Eigenbedingung einfach weglässt.

## 4. Quantitative Bilanz für positives v

Aus §2 und Cauchy folgt stets
$$
v^2\le4(\sqrt{be}+\sqrt{3cd/2})^2\le(4e+6c)o\le6no\le1.5N^2.
$$
Bei $W\le T_0$ ist das globale Ziel $W_0+v^2/320\le T_0$ unmittelbar erfüllt. Sonst genügt $0\le\delta\le23/75$. Alle endlichen Dezimalzahlen in den Beweisen sind rational zu lesen.

### 4.1 Nahbereich bis einschließlich 1/50

Wir verwenden [VZero21](zero.md), §§4–5. Dort bezeichnen $Z_e$ die Summe der quadratischen spurlosen Beiträge des geraden Blocks, $B_0=e+c/2$ sowie
$$
J=10/3+\delta-0.22b-0.66d,\quad I=4/3+\delta-b-0.17d,\quad
Q=J^2/12+I^2/8-2(c-B_0)^2.
$$
Es gelten $W_0\le Q$ und $Z_e\ge t^2-3to\ge t^2-0.4o$. Angenommen $W_0+0.01275o\ge T_0$. Beim Ausmultiplizieren von $Q$ schätzen wir die Quadrate der beiden Abzüge mit den Faktoren $0.66,1$ gegen die Abzüge selbst. Das ergibt $o\le0.06$. Nun genügen die Faktoren $0.04,0.06$. Damit
$$
Q\le T_0+8\delta/9+5\delta^2/24-0.419o-2(c-B_0)^2.
$$
Daraus folgen $o\le0.044$, $|c-B_0|\le0.095$, $0.25c\le e\le0.97c$ und $\sqrt{3ae}+\sqrt{3bd}\ge0.70c$. Die Kostenschranke aus §5 von VZero21 gilt hier mit $k=1.70$, $\mu=1.0155$. Für $K=k-3\mu/4$ genügt die quadratische Bedingung $\mu((c-e)^2+Kce)\le Kc^2$ an den beiden Randverhältnissen. Folglich
$$
W_0\le Q-1.0155Z_e
 \le T_0-\tfrac89(0.0155)\delta+
 \left(\tfrac5{24}+\tfrac5{12}1.0155\right)\delta^2-0.0128o .
$$
Der Defektterm ist für $0\le\delta\le1/50$ nichtpositiv. Insgesamt also $W_0+0.01275o\le T_0$. Wegen $4e+6c\le3(4/3+\delta)\le4.06$ gilt sogar $W_0+v^2/320\le T_0$, einschließlich der vorgeschlagenen Schranke mit $1/750$. Siehe [Nearby.lean](../lean/Nearby.lean).

### 4.2 Fernbereich von 1/50 bis 23/75

Wir benutzen die beiden normierten Gruppen aus [VZero21](zero.md), §§6–8. Ersetzt wird der Winkelschritt, da $W_0$ auch knapp unter $T_0$ liegen kann. Ist $W_0<T_0-0.004$, so gilt $W_0+1.7\epsilon N\le T_0$ bereits für $0<\epsilon\le0.002$. Andernfalls liefern die Löschung und $2y^2\le(41/25)^2/4$ die Bedingungen $m>0$ und $0\le\theta=y/m\le33/50$.

Die nachfolgende Tabelle enthält nach unten abgerundete, strikte Untergrenzen für die Reserven. Beide Prüfer arbeiten mit exakten Brüchen, prüfen die vollständige Abdeckung und fordern zusätzlich $K_*\le1.30$.

| Rechnung | Blätter | Teilintervalle | gerade Tests | ungerade Tests | gerade Reserve | ungerade Reserve |
|---|---:|---:|---:|---:|---:|---:|
| [alte Abdeckung](../checks/zero/cover.txt) | 42 | 258 | 516 | 16 512 | 0.0000642894 | 0.0000613105 |
| [neue Abdeckung](../checks/positive/cover.txt) | 71 | 491 | 982 | 31 424 | 0.0020235509 | 0.0020188486 |

Cloud erhält für die alte ungerade Gruppe $0.0000613109$ als abgerundeten Wert. Die beiden Prüfer verwenden unterschiedliche rationale Wurzelabschätzungen und eigene Tangenten für die ungerade Gruppe. Für beide reicht $0.00006$. Für die neue Abdeckung nehmen wir $0.002$. Auch der für die neue Blattzahl und Reserve adaptierte [zweite Prüfer](../checks/positive/crosscheck.py) bestätigt dies mit Untergrenzen $0.0020235509$ und $0.0020188489$. Erzeugung und Prüfung sind getrennt. Die mathematische Reduktion auf die Endpunkte steht in VZero21 §§8.1–8.5.

Für das jeweilige Blatt mit Gewicht $\lambda$ lautet das Ergebnis nach Multiplikation der Gruppen mit $n,o$ und Addition
$$
m+\lambda y+\epsilon N\le K_*,\qquad
 K_*^2 W_0\le T_0(m+\lambda y)^2 .
$$
Die zweite Ungleichung folgt durch Konkavität in $\theta$ aus beiden Winkelendpunkten. Da $0<K_*\le1.30$, folgt für $x=\epsilon N\le0.002$
$$
W_0\le T_0(1-0.76x)^2\le T_0-1.7x.
$$
Bei der ursprünglichen Reserve ergibt sich insbesondere $W_0+N/12000<T_0$, da $N=0$ nur bei $L=4$ möglich wäre. Weiter gelten $v^2\le1.5N^2$ und $v^2\le(41/25)^2/4$. Ihr geometrisches Mittel liefert $v^2\le1.02N$. Damit ist
$$
W_0+1.65\epsilon v^2\le T_0.
$$
Die alte Reserve deckt $1/12500$ ab, die neue $1/320$. [Reserve.lean](../lean/Reserve.lean) verarbeitet die universelle Aussage Reserve als Voraussetzung. Die Umsetzung des endlichen Intervallnachweises in diese Aussage erfolgt außerhalb von Lean.

### 4.3 Konsequenz

[Positive.lean](../lean/Positive.lean) ergibt aus den Eingaben für beide Bereiche
$$
972p_2\le89+27\cdot\frac{319}{320}v^2,\qquad
 972p_2\ge91\ \Longrightarrow\ v^2\ge\frac{640}{8613}.
$$
Zum Vergleich lieferte Cloud $25000/337473$. Der Faktor $12500/320=39.0625$ betrifft allein den Koeffizienten des zurückgewonnenen Terms. Er misst keine entsprechende Verbesserung des Maximums.

## 5. Globale obere Schranke

Wir nehmen $W\ge56/45$ an, äquivalent zu $972p_2\ge91.60$. Die Beweisführung benötigt aus §4 nur $W_0\le T_0$. Damit kann alternativ das ursprüngliche Zertifikat in VZero21 benutzt werden.

### 5.1 Erzwungene Viererbesetzung

Wir verwenden die Achsenschranken High und Low aus [der Vorarbeit](projections.md), §2, mit den dortigen Parametern $(-0.61,1)$ und $(1.55,-508/4235)$. Mit der geänderten Schwelle folgt
$$
t_1\le0.71981,\qquad j\ge0.08,\qquad t_1+t_2+t_3<2.0186.
$$
Die dritte Schranke benutzt die gleichmäßige Löschung im oberen Dreierraum und den Dreierblock aus der Vorarbeit, mit $P=(3-t_1-t_2-t_3)^2/3$. Die Einsetzung prüft [Top91.lean](../lean/Top91.lean) mit [Bound91.lean](../lean/Bound91.lean).

Für die gemeinsame Restgröße $R$ nach Löschen der letzten Achse verwenden wir die beiden Schnitte aus VZero21 §3 mit $(3.38,0.313)$ und $(5.57,0.63)$ sowie die verschachtelte Projektion mit $2.44,2.07,1.04$. Hier ist $R$ eine andere Größe als der Projektionsrest aus §3 dieser Notiz. Es folgen aus [Cuts91.lean](../lean/Cuts91.lean)
$$
t_8+1.14j>0.39079,\qquad t_8+2.1j>0.5236,\qquad t_6+1.2t_8+1.6j>0.75906.
$$
Nimmt man $L\le2.565$ hinzu, bilden die neun Ordnungsdifferenzen und die sieben genannten linearen Abstände einschließlich $2.565-L$ sechzehn nichtnegative Größen. [Products91.lean](../lean/Products91.lean) kombiniert 54 ihrer Produkte mit positiven rationalen Gewichten aus [weights91.json](../checks/positive/weights91.json). Die Identität unter $\sum t_i=4$ ergibt $\sum t_i^2<56/27$, ein Widerspruch. Daher $L>2.565$. Der Generator rekonstruiert die rationalen Gewichte aus den gewählten Paaren.

### 5.2 Zwei gemeinsame lineare Schranken

Für $m+\tau v$ wählen wir die folgenden Parameter.

| $\tau$ | $D$ | $\lambda$ | Tangentenpunkt $p$ |
|---:|---:|---:|---:|
| 0.22 | 1.922 | 0.34644 | 1.136 |
| 0.40 | 2.26 | 0.44424 | 1.036 |

Setze $A'=D-4\lambda$, $B'=D-3\lambda-\tau^2/D$, $E'=D-\lambda-1/B'$, $\sigma=\tau^2/E'$. Diese Größen sind positiv und $1/A'+\tau^2/B'\le D$. In §3 setzen wir ein
$$
\begin{aligned}
 2\sqrt{aU}&\le A'a+U/A',&
 2\sqrt{dh}&\le B'h+d/B',\\
 2\tau\sqrt{(b-h)U}&\le B'(b-h)+\tau^2U/B',&
 2\tau\sqrt{bR}&\le DR+\tau^2 b/D,\\
 2\tau g\sqrt{cd}&\le E'd+\sigma cg^2.
\end{aligned}
$$
Entscheidend ist der gleichzeitige Ansatz $B'h+B'(b-h)=B'b$. Zur Kontrolle von $c$ reicht $q+\sigma g^2\le D-2\lambda$. Bei $q\le1$ genügt $g^2\le3/2$. Andernfalls ergibt (1) zusammen mit $(q-p)^2\ge0$
$$
q+\sigma g^2\le p/2+2/(3p)+\sigma/2+\sigma w-(1/(3p)-\sigma/2)w^2.
$$
Beide Quadrate haben positiven Abzugskoeffizienten. Das Maximum der rechten Seite ist durch quadratische Ergänzung in beiden Zeilen höchstens $D-2\lambda$. Somit $m+\tau v\le D-\lambda L$. [Support91.lean](../lean/Support91.lean) rechnet mit exakten Brüchen.

### 5.3 Abschluss

Bei $v\le0.30$ gilt $W\le T_0+0.09<56/45$. Sonst ist $v\le(4-L)/2<0.72$. Zusammen mit der Löschung folgt
$$
W\le m^2+v^2/2+(4-L)^2/8
\le (D-2.565\lambda-\tau v)^2+v^2/2+(4-2.565)^2/8 .
$$
Bei $0.30\le v\le0.52$ verwenden wir die erste Zeile, bei $0.52\le v\le0.72$ die zweite. Die vier Endwerte sind der Reihe nach kleiner als $1.238230,1.237130,1.225304,1.209701$. Konvexität gibt den Widerspruch. [Bridge.lean](../lean/Bridge.lean), fromCoupled, wendet den skalaren Abschluss auf die gemeinsame Bedingung an.

**Welche Information wurde gebraucht?** Die neue Abhängigkeit von $f$ schränkt §3 ein, wird im letzten Schritt aber bis auf $g^2\le3/2$ verworfen. Die Verbesserung von $91.84$ auf $91.60$ nutzt die gemeinsame Richtung $H$, die reelle Spektralbedingung (1), die angepassten Besetzungsschranken und die Bilanz für $W_0$. Die Verbesserung des Verlustkoeffizienten und die Verbesserung der absoluten Grenze sind getrennte Resultate.

## 6. Was an der Zielzahl 91 scheitert

[Bridge.lean](../lean/Bridge.lean), gap_91, gibt einen exakten Zeugen **nur für die Skalarbedingungen Coupled**. Setze
$$
\begin{aligned}
 L&=2.52,\quad (a,b,c,d,e)=(0.3125,0.21,0.25,0.14,0.0875),\\
 (U,R,h,q,g)&=(0.082,0.0055,0.198,1,1.22),\\
 (f,r,\|CE\|_{\mathrm{angesetzt}})&=(0.06,0.07,0.14),\\
 (m,v,y)&=(0.898,0.568,0.31).
\end{aligned}
$$
Für die fünf Beiträge $P,Q,X,Y,Z$ der Lean-Definition wähle $0.32,0.328,0.062,0.067,0.45$. Sie sind obere Rechenzeugen für die beiden Summen in der Definition und erfüllen die dortigen quadratischen Schranken. Damit $W=1.225128$ und $58+27W=91.078456$. Auch die neue Defektbilanz ist mit diesen Zahlen vereinbar. Bei $2f^2<d^2$ ist Clouds veränderlicher Term hier inaktiv.

Diese Zahlen enthalten weder zehn natürliche Besetzungen noch einen Vektor mit 210 Komponenten. Die zusätzliche Spektralbedingung für $L$ in §5.1 setzt einen höheren Schwellenwert voraus. Der Zeuge widerlegt die Implikation aus Coupled allein. Eine reine Verschärfung im Bereich $2f^2>d^2$ kann diesen Zeugen nicht treffen.

## 7. Nachtrag aus dem Widerlegungsversuch – gleichzeitige Kontrolle von CE und CF

Das Beispiel in §6 lässt sich durch einen zweiten Basiswechsel ausschließen. Dabei erzwingt die Richtung von $CE$ die beiden Zweiergruppen. Sie dürfen sich von denen in §2 unterscheiden. Beide Rechnungen liefern basisunabhängige Normschranken.

Bei $cde>0$ sei $s=\|CE\|^2/(ce)$. Dann gilt die scharfe Abschätzung
$$
\boxed{\frac{\|CF\|^2}{cd}+\frac{\|CE\|^2}{ce}\le2.} \qquad\text{(2)}
$$
Sie gilt für beliebige Blockdaten. Die Form ohne Nenner ist $e\|CF\|^2+d\|CE\|^2\le2cde$ und gilt auch in den Nullfällen.

**Erste Abschätzung.** Die Projektion auf die äußere Richtung $\star E/\sqrt e$ hat für normiertes $C$ Massenanteil $s$. Auf diesem Teilraum, dessen Elemente reine Tensoren sind, ist die Multiplikation mit normiertem $F$ durch eins beschränkt. Äußerlich folgt das durch Testen gegen komplementäre Einformen. Innerlich hat die Multiplikation mit einer normierten Zweiform auf Einformen Norm höchstens eins. Für die Rieszkomponenten aus §3.1 erhält man hier $x^2\le1$, $x^2+x'^2\le3/2$. Gewichtetes Cauchy liefert für $\tau\ge0$, $D>\tau$ und $1/(D-\tau)+1/(2D)\le1$
$$
g^2\le (D-\tau s)\left(\frac{x^2}{D-\tau}+\frac{x'^2}{D}\right)\le D-\tau s.
$$
Insbesondere ist $g^2+s\le2.281$. Das widerlegt den ersten Zeugen in §6. Verringert man $\|CE\|$ auf $0.125$, so überlebt er alle diese gewichteten Tests. Die Rechnungen stehen in [Complement.lean](../lean/Complement.lean).

**Schärferer Beweis von (2).** Normiere zunächst $c=d=e=1$. Nach Abspaltung des äußeren Volumens ist $CE$ eine innere Zweiform. Wähle eine unitäre innere Basis, in der diese nur in 12 und 34 lebt. Dies ist die Kongruenz aus §2, diesmal angewandt auf $CE$. Bezeichne mit $\Pi$ die Projektion auf diese beiden inneren Zeilen, die äußeren Richtungen bleiben frei. Dann $s\le\|\Pi C\|^2$ nach Cauchy in den komplementären äußeren Indizes.

Für jedes gemischte Einheits-$J$ gelten in **jeder** solchen Aufteilung mit $j_1+j_2=d_1+d_2=1$ die ersten Produktschritte aus §2. Zusätzlich zählt man die beiden diagonalen Ausgänge doppelt. Es ergibt sich
$$
\|JF\|^2+\|\Pi(JF)\|^2
 \le 1+2\sqrt{j_1d_2j_2d_1}+j_1d_1+j_2d_2
 \le 2.
$$
Die letzte Ungleichung benutzt $2\sqrt{j_1d_2j_2d_1}\le j_1d_2+j_2d_1$. Hier wird keine Nullbedingung für die Kreuzkeile von $F$ benötigt. Die inneren Komplementzeilen vertauschen 12 und 34 und erhalten auch den Raum der anderen vier Zeilen. Setze $u=\|\Pi C\|$, $v'=\|(I-\Pi)C\|$, $x=\|\Pi\star(JF)\|$, $y'=\|(I-\Pi)\star(JF)\|$. Dann
$$
|[CJF]_{\mathrm{vol}}|^2\le (ux+v'y')^2
 \le(u^2/2+v'^2)(2x^2+y'^2)
 \le2-u^2\le2-s .
$$
Das Supremum über $J$ beweist (2). Die Konstante ist optimal. Für $C=e_{23}e_{9,10}$, $E=e_{5678}$ und $F=e_1e_{567}$ haben alle drei Formen Norm eins und beide Produkte Norm eins. [Diagonal.lean](../lean/Diagonal.lean) prüft die doppelte Zählung in den sechs Zeilen und den gewichteten Abschluss.

**Gemeinsame Schranke mit m.** Setze $x_+=\max(x,0)$ und
$$
h_0=\frac{(m-2\sqrt{aU}-qc)_+^2}{4d},\qquad
 \mu=\min\{\sqrt{be},\sqrt{(b-h_0)U}+\sqrt{bR}\}.
$$
Nach §3 ist $0\le h_0\le h\le b$, also $\|BE\|\le\mu$. Somit für $cde>0$
$$
\boxed{\frac{(v-2\mu)_+^2}{4cd}+\frac{(y-f)_+^2}{4ce}\le2.}
$$
Der erste Summand ist zusätzlich höchstens $1+\min(1/2,\sqrt{(1-f^2/d^2)/2})$ aus §2 und unterliegt (1). Bei verschwindenden Massen sind die ungeteilten Formeln in §3 zu benutzen.

**Dritter Zeuge.** Die verschärfte (2) schließt auch die Variante mit $\|CE\|=0.125$ aus. Behalte nun alle anderen Zahlen aus §6 einschließlich $m,v,y$ bei und ändere nur
$$
f=0.0989,\qquad \|CE\|_{\mathrm{angesetzt}}=0.10555 .
$$
Dann ist $2\|CE\|_{\mathrm{angesetzt}}+f=0.31$. Sowohl (2) als auch die gesamte Gewichtsfamilie, die gemeinsame Bedingung Coupled und die neue quantitative Bilanz sind mit diesen Zahlen vereinbar. [Diagonal.lean](../lean/Diagonal.lean), final_gap, prüft das exakt. Das Beispiel ist nahe beiden Übergängen $g^2+s=2$ und $2f^2=d^2$. Es zeigt, dass diese Blockinformation allein nicht ausreicht. Es gibt keinen zugehörigen Feldzeugen in diesem Paket.

Ein nächster Versuch sollte den gemeinsamen Gleichheitsfall der beiden verschiedenen Zweiergruppen untersuchen. Für nahezu maximales $g^2$ muss das Produkt in §2 nahezu alle Zeilenabschätzungen sättigen. Gleichzeitig verlangt (2) in der von $CE$ bestimmten Basis fast gleiche Beiträge in der gewichteten Cauchy-Ungleichung. Eine quantitative Vereinbarkeit dieser Anforderungen bleibt offen.
