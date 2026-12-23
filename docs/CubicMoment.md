# Die scharfe kubische Schranke auf der Sphäre

19. Dezember 2026 · Mathematische Arbeitsnotiz zum [Schwellenproblem](KappaStar.md)

**Ziel.** Für eine reelle Vierform auf $\mathbb R^{10}$ gilt in der Normierung des Projekts

$$
 C(X)^2\ \le\ \frac{72}{7}N(X)^3 .
$$

Die Cayley-Form erreicht Gleichheit. Es folgt ein analytischer Beweis zur kritischen Prüfung. Der [Lean-Beweis](../MAATSO10/CubicMoment.lean) deckt den letzten Schritt aus den Spektraldaten ab. Die Konstruktion dieser Daten in den Abschnitten 1 bis 3 ist ein handschriftlich nachvollziehbares Argument mit [separaten symbolischen Tests](../tools/spin_check.py). Die vollständige Verbindung zu den Lean-Koordinaten bleibt zu formalisieren. Über die Quartik folgt hieraus noch keine Aussage.

## 1. Die Spurformeln

Homogenität und Vorzeichenwechsel erlauben $N(X)=14$ und $C(X)\ge0$. Der Nullvektor ist trivial. Auf $\Lambda^\bullet\mathbb C^5$ seien $E_j$ die äußeren Multiplikationen mit dem $j$-ten Basisvektor und $I_j=E_j^*$ die Kontraktionen. Setze

$$
 \gamma_{2j-1}=E_j+I_j,\qquad \gamma_{2j}=i(E_j-I_j).
$$

Die zehn hermiteschen Matrizen erfüllen $\gamma_a\gamma_b+\gamma_b\gamma_a=2\delta_{ab}$. Auf dem geraden Teil der Dimension 16 wirkt die hermitesche Matrix

$$
 S=-\sum_{|J|=4} X_J \gamma_J ,
$$

mit streng aufsteigender Indexfolge. Jedes nichtleere gerade Wort vom Grad kleiner als zehn ist spurfrei. Konjugation durch ein Produkt aus einem enthaltenen und einem fehlenden Generator kehrt sein Vorzeichen um und erhält die Parität. Das Volumenwort hat rein imaginäre Spur. Damit gelten

$$
 \mathrm{tr}\thinspace S=0,\quad
 \mathrm{tr}\thinspace S^2=16N,\quad \mathrm{tr}\thinspace S^3=16C,\quad
 \mathrm{tr}(S\,i\gamma_a\gamma_b)=0\quad(a\ne b).
$$

Für die kubische Spur tragen zum Realteil genau die Tripel bei, deren drei Indexmengen symmetrische Differenz null haben. Sie bestehen aus drei disjunkten Paaren, die zyklisch zu Vierermengen vereinigt werden. Ihre Vorzeichen sind das Produkt der drei Shuffle-Vorzeichen in der Paarmatrix $Q$. Das zusätzliche Minus in $S$ kompensiert das Quadrat eines Clifford-Paars. Die Spur von $S^3$ ist reell. Die [Kontrolle](../logs/spin_check.txt) zählt 18 900 nichtverschwindende geordnete Einträge und vergleicht alle Koeffizienten mit $\mathrm{tr}(Q^3)$ in aufsteigenden Paaren.

## 2. Zu jedem Eigenvektor gibt es eine passende Ebene

Wir brauchen folgende Aussage für jeden von null verschiedenen geraden Spinor $\psi$. Es existieren orthonormale reelle $v,w\in\mathbb R^{10}$ mit

$$
 (\gamma(v)+i\gamma(w))\psi=0 .
$$

Wähle eine von null verschiedene Koordinate von $\psi$. Ein gerades Produkt der entsprechenden $\gamma_{2j-1}$ vertauscht die Basiswörter bis auf Vorzeichen und bringt diese Koordinate an die leere Menge. Konjugation mit diesem Produkt ändert die einzelnen Generatoren nur um Vorzeichen. Daher genügt der Fall mit skalarem Anteil eins. Schreibe $\psi=1+u+q$ in Graden $0,2,4$.

Wähle einen von null verschiedenen Kovektor $\xi$ mit $\iota_\xi(2q-u\wedge u)=0$. Ein Element von $\Lambda^4\mathbb C^5$ ist die Kontraktion des Volumenelements mit einem Kovektor. Für ein nichtverschwindendes Element kann man diesen Kovektor selbst nehmen, im Nullfall jeden. Dann ist

$$
 \iota_\xi q=(\iota_\xi u)\wedge u,\qquad
 (\iota_\xi u)\wedge q=0.
$$

Die zweite Identität folgt durch Kontraktion von $u\wedge q=0$ und $u^3=0$. Daher vernichtet $\iota_\xi-E_{\iota_\xi u}$ den Spinor. Dieser Operator ist eine nichttriviale komplexe Linearkombination $\gamma(z)$ der zehn Generatoren, weil sein Kontraktionsanteil nicht verschwindet. Aus $\gamma(z)^2=(\sum z_j^2)I$ folgt $\sum z_j^2=0$. Real- und Imaginärteil sind orthogonal und haben dieselbe positive Länge. Gemeinsames Normieren liefert $v,w$. Die [symbolische Prüfung](../tools/spin_check.py) kontrolliert die Polynomidentität im skalaren Koordinatensystem einschließlich $2q=u\wedge u$.

## 3. Die Gewichte

Sei $\ell$ der größte Eigenwert von $S$ und $\psi$ ein normierter zugehöriger Eigenvektor. Der Operator

$$
 \Pi=\tfrac12(I-i\gamma(v)\gamma(w))
$$

ist eine orthogonale Projektion mit Rang acht. Die Gleichung aus Abschnitt 2 gibt $\Pi\psi=\psi$. Nach Abschnitt 1 ist $\mathrm{tr}(S\Pi)=0$. Ergänze $\psi$ zu einer orthonormalen Eigenbasis mit restlichen Eigenwerten $x_i$ und setze $w_i=\langle e_i,\Pi e_i\rangle$. Dann

$$
 0\le w_i\le1,\quad \sum w_i=7,\quad \sum w_i x_i=-\ell,
 \quad x_i\le\ell,\quad
 \ell^2+\sum x_i^2=224,\quad
 \ell^3+\sum x_i^3=16 C.
$$

Die Projektion braucht mit $S$ nicht zu kommutieren. Nur ihre Diagonale in der Eigenbasis geht ein. Dies sind genau die Daten von `MAAT.Benchmark.Moment.Data`.

## 4. In Lean verifizierte skalare Abschätzung

Für $\ell\le12$ gilt $\mathrm{tr}\thinspace S^3\le\ell\mathrm{tr}\thinspace S^2\le2688$. Sonst setze $m=\ell/7$ und

$$
 D_i=w_i(x_i+m)^2+(1-w_i)x_i^2,\qquad
 \sum D_i=224-\tfrac87\ell^2 .
$$

Es folgen $\ell\le14$ und $x_i\le8$, denn für $x_i>8$ wäre $D_i\ge x_i^2>64$, während die Summe kleiner als $64$ ist. Aus

$$
 8D_i+3m^2w_ix_i+2m^3w_i-x_i^3
 =w_i(x_i+m)^2(8+2m-x_i)+(1-w_i)x_i^2(8-x_i)\ge0
$$

folgt durch Summation

$$
 16 C\le \frac{48}{49}\ell^3+8(224-\tfrac87\ell^2)
 =2688-\frac{16}{49}(14-\ell)(3\ell^2+14\ell+196)\le2688.
$$

Der Satz `Moment.sharp` beweist diese Schlusskette mit genau 15 restlichen Eigenwerten. `Moment.conditional_threshold` führt sowohl die Existenz der Spektraldaten als auch die zusätzliche quartische Ungleichung ausdrücklich als Voraussetzungen auf. Die Gleichheit bei $\Phi$ folgt aus den unabhängig bewiesenen Werten $N=14,C=168$. Eine Klassifikation aller Gleichheitsfälle wird nicht vorausgesetzt.
