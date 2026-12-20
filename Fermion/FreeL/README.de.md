# Vier Fermionen auf fünf Orbitalpaaren bei freier Viererbesetzung

Christof Krieg · 20. Dezember 2026 · [English](README.md) · [Übersicht](../README.de.md) · [Prüfanleitung](../README.de.md#reproduktion)

## Ergebnis

Für fünf fest gewählte, disjunkte Orbitalpaare und beliebige zehn reelle oder komplexe Paaramplituden gilt bei Einteilchenreinheit $p_1=7/54$

$$
\boxed{\max p_2=\frac{89}{972}.}
$$

Die vier größten natürlichen Besetzungen müssen am Maximum zusammen $L=8/3$ ergeben. Wir setzen diesen Wert im Beweis nicht voraus. Bei nichtnegativen Amplituden stimmt jeder Maximierer nach einer Umnummerierung der fünf Paare mit

$$
x_*=(3,1,1,1,1,1,1,1,1,1)/\sqrt{18}
$$

überein. Bei beliebigen Vorzeichen oder Phasen gilt diese notwendige Aussage für die **Beträge**. Beliebige Phasen auf diesen Beträgen können die Reinheit verringern.

**Reichweite.** Das Ergebnis gilt im Paarmodell mit zehn Amplituden. Die Frage, ob bei festem $p_1$ ein globaler Maximierer im Raum aller 210 Amplituden in einer geeigneten Orbitalbasis Paarform hat, bleibt offen. Der Beweis setzt weder Stationarität noch eine Bedingung an die Hesse-Matrix voraus. Er erfasst damit auch singuläre oder unentdeckte Kandidaten innerhalb des Paarraums.

### Warum gerade diese Einteilchenreinheit?

Man kann den Vergleichszustand mit einem einzigen Parameter konstruieren. Eine Kante erhält die Amplitude $\sqrt t$, die übrigen neun erhalten die Amplitude eins. Nach Division durch $\sqrt{t+9}$ ergeben sich zweimal der Grad $(t+3)/(t+9)$ und dreimal der Grad $4/(t+9)$. Damit folgt

$$
27D-28=\frac{2(t-9)(13t+27)}{(t+9)^2}.
$$

Für $t\ge0$ und $p_1=7/54$ bleibt nur $t=9$. So entsteht das Verhältnis $3:1$. Diese Rechnung liefert einen Kandidaten. Der Satz vergleicht ihn mit **allen** zulässigen Belegungen der zehn Amplituden. Zum Vergleich liefert die [lineare Reinheitsschranke](../../MAATSO10/Fermion.lean) für reelle Zustände bei demselben $p_1$ den Wert $p_2\le97/972$. Das scharfe Paarmaximum liegt um $2/243$ darunter.

### Wegweiser zum Beweis

Die [geprüften Satztypen](../../logs/purity-free-types.txt) stehen im Namensraum `PairBox.Free`.

| Aussage | Fundstelle |
|---|---|
| Maximum bei freiem $L$ und Besetzung am Maximum | [`all_free_L`, `occupations`](Endpoint.lean) |
| Komplexes Maximum und notwendige Beträge | [`complex_max`, `complex_shape`](Complex.lean) |
| Abstand zum Maximum und fehlende Kanten | [`gap`, `boundary_gap`](Quantitative.lean), [`complex_gap`, `exclude_1023`](Support.lean) |
| Eindeutigkeit bei nichtnegativen Amplituden bis auf Umnummerierung | [`positive_shape`, `sharp_nonnegative`](Rigid.lean) |

## 1. Definitionen und Normierung

Schreibe $E=\{\{i,j\}:0\le i<j\le4\}$ in lexikographischer Reihenfolge. Der Zustand besetzt jeweils zwei vollständige Paare mit Amplitude $x_{ij}$. Setze

$$
N=\sum_{e\in E}|x_e|^2,\quad d_i=\sum_{j\ne i}|x_{ij}|^2,\quad D=\sum_i d_i^2,\quad S=2D.
$$

Hier bezeichnet $D$ allein die Summe der quadrierten Knotengrade. In anderen Teilen des Vierformprojekts hat der Buchstabe eine andere Bedeutung. Für die vier von $k$ verschiedenen Knoten $i,j,l,m$ sei

$$
h_k=x_{ij}x_{lm}+x_{il}x_{jm}+x_{im}x_{jl},\qquad
W=4\sum_k |h_k|^2.
$$

Es gilt $N=1$ und $D=28/27$. Mit Dichtematrizen der Spur eins folgt

$$
p_1=S/16,\qquad 36p_2=W+2S-2=W+58/27 .
$$

Die zehn Besetzungen sind $d_0,d_0,\dots,d_4,d_4$. Die Größe $L$ ist also das Doppelte der Summe der zwei größten Knotengrade. Das ursprüngliche Lean-Prädikat `admissible x L` verwendet die ausgezeichneten Knoten 0 und 1. Bei freiem $L$ ist deren Reihenfolge unerheblich. Im Gleichheitsfall weist `occupations` ausdrücklich nach, dass diese Knoten nach Umnummerierung die größten Grade haben.

**Abgleich mit dem Fockraum.** Für eine geordnete Auswahl von $r$ Orbitalen liefert die Kontraktion die signierten Koeffizienten auf den übrigen $4-r$ Orbitalen. Das Vorzeichen zählt die Inversionen beim Zusammenfügen der beiden aufsteigend geordneten Listen. Die Gram-Matrizen dieser Kontraktionen haben für $r=1,2$ die Spuren $4N,6N$. [`fock.py`](fock.py) prüft mit ganzzahligen Polynomen in den zehn Amplituden und ihren Konjugierten die Diagonalgestalt des Einteilchentensors $T$, die äußere Norm und die Identität

$$
\operatorname{tr}(\Gamma_2^2)=W+2\operatorname{tr}(T^2)-2N^2 .
$$

Diese Zuordnung ist eine separate exakte Rechnung. Der Lean-Beweis beginnt bei den expliziten Gleichungen des Paarmodells.

## 2. Der zentrale Abstandssatz

Schreibe $y_e=|x_e|^2$. Für alle zulässigen Amplituden gilt

$$
\boxed{\sum_{e\in E}\big[(18y_e-1)(2y_e-1)\big]^2
       \le 9720\left(\frac{89}{972}-p_2\right).}
$$

Die rechte Seite ist $10(31-27W)$. Bereits die Nichtnegativität der linken Seite liefert die gesuchte obere Schranke.

Jede fehlende Kante trägt genau eins zur Summe bei. Hat ein Zustand $m$ verschwindende Einträge, gilt daher

$$p_2\le\frac{89}{972}-\frac{m}{9720}.$$

Insbesondere hat jedes unvollständige Muster $p_2\le889/9720$. Das liefert einen einheitlichen Abstand auch dort, wo sich die Wegregel nicht anwenden lässt. Die Konstante des Abstands wird hier nicht als optimal beansprucht.

### Beweis für reelle Amplituden

Sei $\mathcal A$ der Mittelwert über die 120 Umnummerierungen der fünf Knoten. Für eine Funktion $f$ gilt $\mathcal A f(x)=\frac1{120}\sum_{\pi\in S_5} f(\pi x)$. In Lean verwendet `M` die unnormierte Summe. Die positive Anzahl der Summanden kürzt sich heraus.

Die folgende homogene Identität vom Grad acht ist das Zertifikat. Sämtliche 28 Polynome $R_j$, die positiven rationalen Gewichte $w_j$ sowie die vier Koeffizienten von $T_4$ stehen in [squares.txt](squares.txt). Es gilt

$$
 (31N^2-27W)N^2-(27D-28N^2)T_4
  = \mathcal A\left(\sum_{j=0}^{27}w_j R_j^2\right).
$$

$T_4$ ist invariant. Seine vier Summen enthalten die vierten Potenzen, Produkte zweier Kantenquadrate mit gemeinsamem Knoten, Produkte disjunkter Kantenquadrate und Produkte über Vierzyklen. Jedes Monom kommt in seiner Summe genau einmal vor. Der erste Summand hat Gewicht eins und

$$R_0=(18x_{01}^2-N)(2x_{01}^2-N).$$

Einsetzen von $N=1$ und $27D=28$ eliminiert $T_4$. Die übrigen 27 Quadrate sind nichtnegativ. Jede Kante steht in genau zwölf der 120 Umnummerierungen an erster Stelle. Das ergibt

$$
31-27W \;\ge\; \mathcal A(R_0^2)
 =\tfrac1{10}\sum_e [(18y_e-1)(2y_e-1)]^2 .
$$

**Zwei getrennte Prüfungen.** [`check.py`](check.py) entwickelt die homogene Identität über den ganzen reellen Paarraum mit ganzzahligen Koeffizienten nach Beseitigung der Nenner. Die 1.690 Monome mit geraden Knotengraden decken alle möglichen Terme ab. [`Sharp.lean`](Sharp.lean) beweist die benötigte Ungleichung auf der Nebenbedingungsmenge direkt. Dazu benutzt Lean die Umnummerierungen, die Normalisierung, die Gleichung für $D$ und die 27 weiteren nichtnegativen Quadrate. Die lineare Kombination wird in Lean neu konstruiert. Die homogene Identität außerhalb der Nebenbedingungsmenge und die Python-Ausgabe sind keine Prämissen des Lean-Satzes.

**Wie das Zertifikat gefunden wurde.** Durch Vorzeichenwechsel an den fünf Knoten zerfallen die Monome vierten Grades in Paritätsklassen. Bis auf Umnummerierung genügen die Knotenmasken 0, 3 und 15. In jeder Klasse wurden dünn besetzte rationale Linearkombinationen gesucht, die auf allen zehn Kandidaten mit einer schweren Kante verschwinden. Danach wurde die Darstellung als positive Linearkombination ihrer symmetrisierten Quadrate numerisch gesucht und das ausgewählte lineare System rational gelöst. Diese Suche war explorativ. Das feste Zertifikat erlaubt die Prüfung ohne Optimierer und ohne Vertrauen in die Auswahl der Ansatzfunktionen.

### Komplexe Amplituden

Setze $u_e=|x_e|$. Die Nebenbedingungen und die linke Seite der Abstandsschranke ändern sich nicht. Für jede der fünf Summen gilt $|h_k(x)|\le h_k(u)$ durch die Dreiecksungleichung für die drei Summanden. Also $W(x)\le W(u)$ und $p_2(x)\le p_2(u)$. Die reelle Schranke gilt damit für komplexe Amplituden. Die reelle Konstruktion erreicht sie auch hier. Das ist in [`Complex.lean`](Complex.lean) und [`Support.lean`](Support.lean) formalisiert.

## 3. Gleichheit und Besetzungen

Bei Gleichheit muss jede der zehn Zahlen $y_e$ entweder $1/18$ oder $1/2$ sein. Bei $r$ schweren Kanten verlangt die Normierung

$$1=r/2+(10-r)/18,$$

also $r=1$. Liegt diese Kante zwischen 0 und 1, so ergeben sich $d_0=d_1=2/3$ und $d_2=d_3=d_4=2/9$. Damit folgt $L=8/3$. Die fünf Größen $h_k$ des nichtnegativen Kandidaten sind zweimal $3/18$ und dreimal $5/18$, also $W=31/27$.

Für die komplexen Phasen ist bei diesen Beträgen Gleichheit genau dann möglich, wenn auf jedem Viererset die drei Paarprodukte dieselbe Phase haben. Das folgt direkt aus der Gleichheit in den fünf Dreiecksungleichungen, da alle Beträge positiv sind. Diese zusätzliche Phasenbeschreibung ist hier eine analytische Folgerung. Lean formalisiert die notwendige Betragsstruktur und die Erreichbarkeit mit positiven Amplituden.

**Stationäre Lösungen.** Schon $W\ge31/27$ erzwingt im nichtnegativen zulässigen Paarraum die Kandidatenform bis auf Umnummerierung. Die gesamte Menge positiver stationärer Lösungen oberhalb oder auf dieser Schwelle ist damit klassifiziert. Stationäre Lösungen darunter sind für das Maximum unerheblich und in dieser Untersuchung nicht vollständig aufgelistet.

## 4. Ergänzende Prüfung des Randes

### [Regularität](Regular.lean) und die Zahl 60

Eine Abhängigkeit der Gradienten von $N$ und $S$ verlangt auf allen belegten Kanten $d_i+d_j=28/27$. Der Wert folgt durch Mittelung mit den Kantengewichten. Setze $q_i=27d_i/28$. Für jede belegte Kante gilt nun $q_i+q_j=1$.

Für einen vorkommenden Wert $t\ne1/2$ seien $m,n$ die Anzahlen der Knoten mit Werten $t,1-t$. Die gesamte Kantenmasse, die die erste Klasse berührt, trifft auch die zweite. Daraus folgen $mt=n(1-t)$ und $t=n/(m+n)$ mit $1\le m+n\le5$. Dies gilt sogar für isolierte Knoten bei $t=0$. Auch für $t=1/2$ ist $60t$ ganzzahlig. Andererseits ist $60\sum_i q_i=810/7$, ein Widerspruch. Diese Variante des Nennerarguments benötigt keine Zerlegung in Zusammenhangskomponenten.

### [Fehlende Kanten](Path.lean)

Die freie Lagrange-Funktion lautet $F=W-4aN-bS$. [`Differential.lean`](Differential.lean) verknüpft die tatsächlichen Richtungsableitungen mit `normal x a b 0`. Bei einer fehlenden Kante $ij$ ist die entsprechende Komponente von $\nabla F/8$ die Summe aller gewichteten Wege mit drei Schritten von $i$ nach $j$. Bei nichtnegativen Einträgen kann diese Summe nicht verschwinden, sobald ein solcher Weg positives Gewicht hat.

Die Betragsbildung vor der Wegregel ist wichtig. Vorzeichen können sonst zu Auslöschungen führen. Für einen globalen Maximierer erhalten wir nach Betragsbildung wieder einen Maximierer auf dem ganzen reellen Paarraum. Der direkte Abstandssatz umgeht den Lagrange-Schritt vollständig.

| Erste passende Klasse | Anzahl |
|---|---:|
| Wegregel verletzt | 862 |
| Isolierter Knoten | 106 |
| Getrennt in zwei und drei Knoten | 40 |
| Vollständiger bipartiter Graph mit 2 und 3 Knoten | 10 |
| Stern | 5 |
| Vollständiger Graph | 1 |

Das unabhängige Skript verwendet eine Walk-Matrix und Knotengrade. Die Aufteilung in sechs Klassen ist in Python geprüft. In Lean sind die Zahl 1.023 der unvollständigen Muster und ihre einheitliche Schranke direkt bewiesen. Für die kanonische $2\times3$-Anordnung beweist Lean zusätzlich die stärkere spezielle Abschätzung $W\le208/189$, indem es $W\le25/27+s$ mit $W\le(4/3)(1-s)$ kombiniert.

## 5. Stationarität und Hesse-Matrix

Die freien Multiplikatoren sind am positiven Repräsentanten eindeutig $a=29/18$, $b=-1$. In der früheren Schreibweise mit zusätzlichem Term $-2cL$ ist $c=0$ die freie Wahl. Die Eindeutigkeit bezieht sich auf die zwei Multiplikatoren des freien Problems.

Die Ableitungen, die Regularität und die strikte lokale Maximalität auf der offenen Umgebung $x_e>0$ und $x_{01}>1/2$ folgen in Lean. Die Hesse-Eigenwerte sind separat mit exakter Arithmetik kontrolliert. Dazu wird mit $u=(3,1,\ldots,1)$, der Inzidenzmatrix $B$ und $J=[u,\operatorname{diag}(B^Td)u]$ der rationale Orthogonalprojektor $P=I-J(J^TJ)^{-1}J^T$ gebildet. Nach Entfernen der zwei normalen Nullrichtungen von $P\nabla^2 F P$ ist das charakteristische Polynom

$$
(t+32/9)^4(t+56/9)^3(t+184/45).
$$

[`hessian.py`](hessian.py) berechnet dieses Polynom mit SymPy für die acht reellen Tangentialrichtungen im Paarmodell. Die volle Hesse-Matrix des 210-dimensionalen Feldraums ist eine andere Fragestellung.

## 6. Was jetzt offen ist

Die entscheidende offene Frage ist die Übertragung auf allgemeine Vierformen. Eine mögliche Beweisroute wäre zu zeigen, dass bei festem $p_1=7/54$ mindestens ein globaler Maximierer nach Orbitalrotation Paarform hat. Eine andere wäre eine direkt für alle Vierformen gültige Schranke. Weder die lokale Stabilität noch die hier bewiesene Vollständigkeit des Trägergraphen liefert diese Übertragung. Ein Neuheitsanspruch wird nicht erhoben.

## 7. Nachrechnen

Im Hauptverzeichnis prüft `python3 Fermion/FreeL/reproduce.py` das [rationale Zertifikat](sharp.json), die Zuordnung zum Fockraum, die Darstellung der Quadrate und die Übereinstimmung von elf neu erzeugten Lean-Dateien mit dem eingecheckten Stand. Der Lauf benötigt die Python-Standardbibliothek. Die Option `--hessian` erfordert zusätzlich SymPy.

Die beiden Einträge in `sharp.json` enthalten die 28 Zeilen und die vier Koeffizienten von $T_4$. Jede Zeile enthält einen Blockindex, einen Koeffizientenvektor und ein Gewicht. Die Blöcke 0, 1, 2 entsprechen den Paritätsmasken 0, 3, 15 der Knoten mit ungeradem Grad. [`certificate.py`](certificate.py) zählt die Monome vierten Grades in lexikographischer Reihenfolge mit Wiederholung auf und filtert sie nach dieser Maske.

Für die Lean-Prüfung mit Mathlib der [Anleitung](../README.de.md#reproduktion) folgen. Die Voraussetzungen lassen sich mit `lake env lean tools/FreeLStatements.lean` anzeigen. Die [32 Abfragen](Audit.lean) sind im [gemeinsamen Lean-Protokoll](../../logs/purity-axioms.txt) enthalten. Der [Referenzlauf](../../logs/purity-computation.txt) beginnt mit den exakten Rechnungen für freies $L$. Die späteren Rechnungen betreffen den Zweigwechsel bei festem $L$.
