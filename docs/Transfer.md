# Die Schranke von Maatis Cloud und die Grenze der vier Bedingungen

**Prüfbericht vom 19. Dezember 2026** · [Schwellenproblem](KappaStar.md) · [Lean-Verbindung](../MAATSO10/TransferGeometry.lean) · [Endresultat](../MAATSO10/SharpStrict.lean) · [Rationale Kontrolle](../logs/transfer.txt)

**Fortsetzung** · Der [Bericht zur sechsten Bedingung](Six.md) verschärft die historische Grenze dieses Abschnitts auf 1,62236 und untersucht konstantes K. Die [neuen Spektralabschätzungen](Twelve.md) ergeben $\kappa_* < 1{,}1575$ und Stabilität für konstantes K ≥ 0,0351.

## Ergebnis im Vierformmodell

Die Rechnung aus `Transfer.lean` hält der Prüfung stand. Alle geometrischen Voraussetzungen sind jetzt in Lean aus den 210 reellen Koordinaten hergeleitet. Sie gelten **gleichzeitig für dieselben $r,d$**. Bei $v=1,\ \lambda=3,\ M=6,\ g=3,\ a=0.08355109347883612,\ b=0.14786264428575807$ ist für jedes $\kappa\ge12/5$ die einfache Einheitsbahn mit $Y=0$ genau die Menge aller Grundzustände des statischen Zweifeldpotentials. Die Grenzstelle $12/5$ ist eingeschlossen.

Mit einer zweiten, nach dem Vergleich entwickelten Rechnung erhält man sogar

$$
 \boxed{0.76453729957994237228 < \kappa_{\mathrm{C}}\le\kappa_*
 <\kappa_{\mathrm{S}}<2.162442185333484.}
$$

Die einfache Bahn ist bereits am exakten Wert $\kappa_{\mathrm{S}}$ die gesamte Grundzustandsmenge. Abschnitt 6 zeigt, warum bei echten Vierformen die Schranke strikt ist. Die mögliche Gleichheit $\kappa_*=\kappa_{\mathrm{C}}$ bleibt offen.

## 1. Was genau widerlegt wurde

Der frühere Extrempunkt des **schwächeren skalaren Problems** hat $r^2=n/8$, $d^2=7n/8$, $p=7n^2/8$ und $c\simeq-0.96535477$. Die [Fallprüfung](../MAATSO10/SharpResult.lean) ergibt

| Prüfung | Ergebnis |
|---|---|
| $n=r^2+d^2$ | Gleichheit |
| $5nd^2\le4p$ | Verletzt, denn $5nd^2-4p=p>0$ |
| $8r^2d^2\le p$ | Gleichheit |
| $\lvert c\rvert\le3rd^2+5.59d^3$ | Erfüllt, sogar der letzte Summand allein reicht |

Die entscheidende Änderung ist der Faktor $5/4$ bei der unteren Schranke für $p$. Das alte Tupel hat bei $\kappa=2.4$ negative Energie. [`old_obstruction_excluded`](../MAATSO10/SharpResult.lean) schließt auch einen Reparaturversuch durch andere $r,d$ bei festem $n,p,c$ aus. Kein Tupel mit $n\ge0$, $p>0$ und nichtpositiver Energie bei $12/5$ erfüllt die vier Bedingungen mit irgendwelchen nichtnegativen $r,d$. Das ist die Kontraposition des geprüften skalaren Transfers.

## 2. Die schärfere Abschätzung des äußeren Quadrats

Der wesentliche neue Schritt ist

$$
 4\|X\wedge X\|^2\le3D(X),\qquad 5D(X)\le4P(X).
$$

Die zweite Aussage folgt unmittelbar aus der bestehenden Identität $P=2D-\|X\wedge X\|^2$. Die analytische Notiz zu Brent Borgers argumentierte über Normalformen auf dem neundimensionalen Komplement. Der Lean-Beweis nutzt die bereits vorhandenen Erzeugungs- und Vernichtungsoperatoren auf Teilmengen.

### Wo der Faktor verloren ging

Betrachte den Drei-Loch-Zustand $x$ mit einer fest besetzten Achse $i$, also `put i x = 0`. Zu einer schiefsymmetrischen Paarmatrix $w$ seien $y=\mathrm{kill}(w,x)$ und $R_j=\mathrm{rowPut}(w,j,x)$. Dabei ist $y$ ein Ein-Loch-Zustand mit derselben fest besetzten Achse. Es gilt

$$
 \sum_j\|\mathrm{take}_j y\|^2=9\|y\|^2,\qquad
 \|\mathrm{take}_i y\|^2=\|y\|^2 .
$$

Die Paarvernichtung liefert $2\|y\|^2=-\sum_j\langle \mathrm{take}_j y,R_j\rangle$. Der Summand für $i$ verschwindet. Durch Ausmultiplizieren der Quadrate $\|4R_j+\mathrm{take}_j y\|^2$ für $j\ne i$ folgt

$$
 \|y\|^2\le2\sum_j\|R_j\|^2 .
$$

Die ursprüngliche Abschätzung nutzte nur die Nichtnegativität dieser Summe. Die Kommutatoridentität ergibt jetzt

$$
 \|\mathrm{make}(w,x)\|^2
 =\|w\|^2\|x\|^2+\|y\|^2-\sum_j\|R_j\|^2
 \le\tfrac32\|w\|^2\|x\|^2 .
$$

Hier geht die frühere Schranke $\|y\|^2\le\|w\|^2\|x\|^2$ ein. Die feste Achse ist wesentlich. Bei der Kontraktion der Vierform mit Achse $i$ verschwindet jeder weitere Beitrag mit erneutem Index $i$ durch Antisymmetrie. [SharpPair](../MAATSO10/SharpPair.lean) prüft den Operatorbeweis, [SharpWedge](../MAATSO10/SharpWedge.lean) setzt die kontrahierten Zustände ein, summiert die lokalen Abschätzungen und wechselt in eine Eigenbasis des Kontraktionstensors.

**Schärfetest.** Die Summe aller zehn Produkte aus fünf disjunkten Koordinatenpaaren hat $N=10$, $D=240$, $P=300$ und $\|X\wedge X\|^2=180$. Die Konstante $3/4$ wird erreicht. Der allgemeine Beweis ist in Lean, die Werte dieses Gleichheitsbeispiels stammen aus einer [separaten ganzzahligen Rechnung](../tools/check_transfer.py). Das Beispiel widerlegt weiterhin die frühere Vermutung $1/2$ für zehn Dimensionen.

## 3. Die kubische Abschätzung

Für die **geordneten** Paare des Lean-Projekts sei $G=QQ^\mathsf T$, $J_{ij}=\delta_{ij}-\delta_{i^{\mathrm{swap}},j}$. Dann gelten $\|J\|^2=180$, $\langle J,Q\rangle=0$ und $\langle J,G\rangle=48N$. Subtraktion der Komponente in Richtung $J$ erhält die Paarung mit $Q$ und ergibt

$$
 \|G-\tfrac4{15}NJ\|^2=16\mathrm{tr}_4-\tfrac{64}5N^2 .
$$

Zusammen mit $\|Q\|^2=24N$, $\langle G,Q\rangle=8C$ und $\mathrm{tr}_4\le6N^2$ folgt aus Cauchy–Schwarz

$$
 |C|^2\le\tfrac{156}{5}N^3 .
$$

Die rationale Aufrundung ist zulässig, da $5.59^2=31.2481>31.2$. [SharpCube](../MAATSO10/SharpCube.lean) beweist beide Aussagen ohne Übernahme einer geometrischen Hypothese. Diese gröbere, vollständig formalisierte Kubikschranke genügt für den Transfer. Der separate [Spinoransatz](CubicMoment.md) wird hier nicht gebraucht.

## 4. Dieselbe Projektion für alle Voraussetzungen

[`MAAT.Cone.transfer_geometry`](../MAATSO10/TransferGeometry.lean) wählt einen nächsten Punkt auf der einfachen Einheitsbahn und dreht ihn auf $e_{1234}$. Setze $r$ gleich dem ersten Koeffizienten im gedrehten Feld, $Z=X-re_{1234}$ in diesen Koordinaten und $d=\sqrt{N(Z)}$. Maximale Überlappung einschließlich Vorzeichen ergibt $r\ge0$. Es genügt eine einzige solche Wahl. Eindeutigkeit wird nirgends vorausgesetzt.

1. Orthogonalität liefert $n=r^2+d^2$.
2. Die Spektralabschätzung [`spectral_tail`](../MAATSO10/ConeDistance.lean) und maximale Überlappung liefern $nd^2\le D(X)$. Erst zusammen mit $5D\le4P$ folgt $5nd^2\le4p$. Die Schätzung $D\ge nH$ für die Spektralsumme $H$ allein würde den Faktor $5/4$ nicht liefern.
3. Der Rest hat keine Komponenten mit drei oder vier inneren Indizes. `normal_floor` liefert $8r^2d^2\le p$.
4. Entwicklung der Kubik und `curvature_floor` liefern $|C(X)|\le3rd^2+|C(Z)|$. Abschnitt 3 liefert den Restterm $5.59d^3$.

Damit lässt sich der Satz [`Transfer.benchmark`](../MAATSO10/Transfer.lean) direkt auf $p>0$ anwenden. Für $p=0$ folgen $D=C=0$ und außerhalb der einfachen Einheitsbahn strikt positive radiale Energie. Das Argument teilt an dieser Stelle weder durch $p$ noch durch $n$. Die vorhandene exakte Minimierung in der zweiten Vierform liefert den vollständigen Satz `MAAT.Benchmark.transfer_ground`. `transfer_strict` vergleicht mit der angenommenen globalen Schwelle.

## 5. Exakte Grenze der verbesserten skalaren Bedingungen

Hier werden die vier Bedingungen mit den festgelegten $a,b$ isoliert untersucht. Die folgende Zusatzrechnung stammt aus der Gegenprüfung. Setze

$$
 f=\frac{135}{128},\qquad m=\frac{6+2b^2/9}{6+2fa},\qquad
 \kappa_{\mathrm{S}}=\frac{8b^2}{3-(3+fa)m^2}.
$$

Warum ist $f$ die zentrale Zahl? Die Schranken $p\ge(5/4)n(n-r^2)$ und $p\ge8r^2(n-r^2)$ schneiden sich für $d>0$ bei $r^2=5n/32$. Dort ist $p\ge fn^2$. Für $p\ge fn^2$ hinterlässt die quadratische Ergänzung in $c$ bei $\kappa_{\mathrm{S}}$ den nichtnegativen Rest $(3+fa)(n-m)^2$.

### Ausschluss des zweiten Bereichs

Angenommene negative Energie würde daher $p<fn^2$ erzwingen. Aus beiden unteren Schranken folgt $r^2>27n/32$. [SharpScalar](../MAATSO10/SharpScalar.lean) beweist dann $r^2>0.795$ sowie die Alternative $r^2>0.82$ oder $n<0.975$. Zusätzlich gelten $n<1.23$ und $K_{\mathrm{eff}}\ge0.0628$. Für $u=|c|/p$ liefert die Kubikschranke

| Bereich | Schranken | Untere Schranke für $(ap+bc+K_{\mathrm{eff}}c^2)/p$ |
|---|---|---:|
| $r^2>0.82$ | $p\ge6.56d^2$, $u\le0.415+0.853d$ | $0.0001$ |
| verbleibender Bereich | $p\ge6.36d^2$, $u\le0.421+0.88d$ | $-0.0015$ |

Die Rechnungen verwenden Quadrate um rationale Stützstellen und stehen in `Strong.large_overlap` und `Strong.nonneg`. Im zweiten Bereich gilt zusätzlich $p\le1.1$. Der radiale Term ist größer als $3(0.025)^2=0.001875$, der mögliche Verlust höchstens $0.00165$. Der Fall $p=0$ wurde für echte Felder bereits in Abschnitt 4 erledigt.

### Gegenprobe auf eine weitere Senkung

Das neue abstrakte Tupel

$$
 n=m,\quad r^2=5m/32,\quad d^2=27m/32,\quad p=fm^2,\quad
 c=-2b(8/\kappa_{\mathrm{S}}+2m/9)
$$

erfüllt alle vier Bedingungen. Bei $\kappa_{\mathrm{S}}=2.162442185333483327889\ldots$ hat es Energie null, für jedes $0\le\kappa<\kappa_{\mathrm{S}}$ negative Energie. [`Strong.scalar_limit`](../MAATSO10/SharpResult.lean) beweist genau diese Aussage. Die vier Bedingungen allein können daher keine kleinere universelle Obergrenze für diese skalare Aufgabe liefern.

## 6. Warum das neue Zahlentupel keine echte Vierform sein kann

Der Grenzfall aus Abschnitt 5 lässt sich mit einer zusätzlichen Aussage über denselben Rest $Z$ ausschließen. [`floor_remainder`](../MAATSO10/TransferGeometry.lean) verstärkt die Abschätzung der normalen Richtung zu

$$
 P(re+Z)\ \ge\ 8 r^2 d^2 + \tfrac12 D(Z).
$$

Die Entwicklung von $P$ bei $re+Z$ und $-re+Z$ lässt die ungeraden Terme in $r$ verschwinden, wenn man beide Werte addiert. Ziehe die obere Schranke $P(-re+Z)\le2D(-re+Z)$ ab. Nach der bereits bewiesenen Abschätzung der inneren Indizes bleibt zusätzlich zu $8r^2d^2$ mindestens $2P(Z)-2D(Z)$. Genau hier ergibt $5D(Z)\le4P(Z)$ den positiven Rest $D(Z)/2$.

Daraus folgt für dieselbe Projektion

$$
 p=8r^2d^2\quad\Longrightarrow\quad D(Z)=0
 \quad\Longrightarrow\quad C(Z)=0
 \quad\Longrightarrow\quad |c|\le3rd^2 .
$$

Die in Abschnitt 5 erreichte Gleichheit ist dadurch unzulässig. Der [strikte Beweis](../MAATSO10/SharpStrict.lean) prüft auch alle anderen möglichen Darstellungen. Falls $r^2>5n/32$, ergibt `large_overlap` bereits strikte Positivität bei $p>0$. Für $r^2\le5n/32$ könnte eine nichtpositive Energie nur bei $n=m$, $p=fn^2$ und $r^2=5n/32$ auftreten. In diesem Fall gilt $r<0.4$, $d^2=27n/32$ und $|c|\le3rd^2<1$. Das quadratische Minimum bei $c\simeq-1.157935$ ist unerreichbar. `strict_small` schließt die ganze verbleibende Möglichkeit durch eine exakte Quadratschätzung aus.

Damit gelten `Strong.strict_upper` und `Strong.exact_at_top` für das Vierformmodell. Diese Aussage über den strikten Rand beruht auf zusätzlicher Geometrie.

### Quantitative Gegenprobe in der Nähe des Grenzfalls

Aus dem [Restfeldsatz](../MAATSO10/Residual.lean) folgt für jeden solchen normalen Rest

$$
 \boxed{7\left(\max\{0,|c|-3rd^2\}\right)^2
 \le 85 d^2 (p-8r^2d^2).}
$$

Die Projektionsidentitäten für $N(U)$ und $D$ ergeben mit $70J_{45}=\|Z\wedge Z\|^2\le3D/4$ die Schranke $56N(U(Z))\le85D(Z)$. Aus $\langle U(Z),Z\rangle=C(Z)/2$ folgt $14C(Z)^2\le85 N(Z)D(Z)$. Setze $N(Z)=d^2$ ein und verwende die verschärfte Untergrenze für $p$. Diese Bedingung begrenzt die Kubik auch bei kleinem, positivem Abstand von der Gleichheit. Sie wird für die obere Schranke in diesem Bericht nicht vorausgesetzt. Die weitere Optimierung mit der sechsten Bedingung steht im [Folgebericht](Six.md).

Die drei [Abfragen zum Restfeld](../logs/residual.txt) werden als Importtest wiederholt. Sie sind inzwischen in den 806 Hauptabfragen enthalten.

## 7. Prüfung des übergebenen Pakets

Christof übermittelte das als Maatis Cloud gekennzeichnete Archiv `MAAT_Kappa_Cayley.zip`. SHA-256 des Archivs

```text
0828141f75f0e07cb4581de9bf61c648c4388b62ab8f98dbdf761984be8d4184
```

- [Transfer.lean](../MAATSO10/Transfer.lean) und [CloudCayley.lean](../MAATSO10/CloudCayley.lean) sind bytegleich mit den Eingaben `Transfer.lean` und `Cayley.lean`. Der zweite Dateiname vermeidet eine Kollision im Projekt. Die [Geometrieverbindung](../MAATSO10/TransferGeometry.lean) und alle Dateien mit Präfix `Sharp` in diesem Erweiterungsschritt sind zusätzliche Arbeit von OpenAI Codex.
- `cloud_polynomial` identifiziert das zweite Zertifikat mit dem reduzierten Potential auf $X=-t\Phi$, einschließlich Vorzeichen und positivem Multiplikator. `cloud_rational_test` beweist die beiden rationalen Tests für das tatsächliche Modell. Die [eigene algebraische Klammer](KappaStar.md) ist enger.
- Die sieben Spektralblöcke stimmen nach Umrechnung auf $(36-h_C,h_P-168)$ einschließlich der Vielfachheiten überein. Alle 5 120 angegebenen Energien wurden aus den tabellierten $N,C,P$ mit der im Paket verwendeten gerundeten Kopplung nachgerechnet. Größte Abweichung rund $1.24\cdot10^{-16}$. Zehn Einträge melden einen irregulären Optimierungsabschluss. Die CSV enthält keine 210-komponentigen Endvektoren. Die Nachrechnung belegt die interne Konsistenz der Energieangaben. Sie ist keine Wiederholung der Optimierung.
- [`tools/check_transfer.py`](../tools/check_transfer.py) prüft die Quellprüfsummen, beide abstrakten Grenzfälle und das Fünf-Paare-Beispiel. Mit dem optionalen Originalarchiv prüft es zusätzlich die Tabellen und das Spektrum. Das ZIP von Cloud selbst wird nicht mitveröffentlicht.

```sh
sh tools/check.sh
lake env lean tools/Residual.lean
python3 -B tools/check_transfer.py
python3 -B tools/check_transfer.py /path/to/MAAT_Kappa_Cayley.zip
```

[Prüfergebnisse](../logs/transfer.txt) · [Abhängigkeiten](../logs/axioms.txt) · [Aussagen und Definitionen](../logs/statements.txt) · [Buildvergleich](../logs/primary.txt). Eine externe Begutachtung der Übersetzung und der physikalischen Interpretation steht aus.
