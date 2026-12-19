# Die zwölfte Bedingung für Vierformen

**19. Dezember 2026** · Basis `3284ed7` · [Vorige Rechnung](Eleven.md) · [Übergabe](Cloud_Twelve.md) · [Lean-Satztypen](../logs/statements.txt) · [Reinheiten](Fermion.md)

## 1. Ergebnis für den alten Kandidaten

Sei $N=\|X\|^2$, $W=\|X\wedge X\|^2$, $D=4N^2-\operatorname{tr}(T^2)$ und $P=2D-W$. In einem beliebigen Orthonormalrahmen bezeichne $H_k$ die Summe der letzten $k$ Diagonaleinträge von $T$. Bei geordneten absteigenden Eigenwerten sind dies die kleinsten $k$ Besetzungszahlen. Es wird keine Entartung vorausgesetzt.

| Voraussetzung | Ursprünglicher Transfer | Gemeinsame numerisch gewählte, rational geprüfte Grenze der zwei Abschätzungen | Gewichtete Lean-Grenze |
|---|---:|---:|---:|
| $H_4\le0.288N$ | $W\le0.67122N^2$ | $W<0.655096N^2$ | **$W\le0.6336N^2$** |
| $H_4\le0.295N$ | $W\le0.70524N^2$ | $W<0.675144N^2$ | **$W\le0.649N^2$** |

Die strikten Aussagen der mittleren Rechnung setzen $N>0$ voraus. Für $N=0$ ist $W=0$. Der [neue Hauptsatz](../MAATSO10/CutWeights.lean) gilt ohne Normierung:

$$
\boxed{W\le \frac{11}{5}NH_4}.
$$

Damit folgt im normierten Fall aus $W=0.71$ bereits $H_4\ge71/220=0.322727\ldots$. Für $D=1.499252$, $N=1$ und $H_4\le0.288$ gilt sogar $P\ge2.364904$. Die [formale Widerlegung](../MAATSO10/TwelveChecks.lean) `last_three_impossible` verknüpft das alte Spektrum und $W$ auch bei der früheren Amplitude $39/40$ mit dem Modell. Die zusätzliche notwendige Bedingung $P<2.322N^2$ aus [TenWindow](../MAATSO10/TenWindow.lean) wird für diesen Ausschluss nicht benötigt.

## 2. Prüfung der geometrischen Brücke

Zerlege $X=A+B+C_2+D_3+E_4$ nach genau null bis vier äußeren Indizes im vierdimensionalen Summanden. Die quadrierten Normen heißen $a,b,c,d,e$. Für $U=X-A$ gilt $u=\|U\|^2=b+c+d+e$, $N=a+u$ und $H=H_4=b+2c+3d+4e$. Insbesondere $2u-H\le b\le(4u-H)/3$. Die Buchstaben stehen hier für Blockmassen, nicht für die Koeffizienten des Potentials.

Wegen der sechs inneren Dimensionen verschwinden $A\wedge A$ und $A\wedge B$. Schreibe $J=A\wedge C_2$, $K=B\wedge B$, $G=A\wedge(D_3+E_4)$, $p=\|J\|^2$, $q=\|K\|^2$, $g=\|G\|^2$, $v=\|U\wedge U\|^2$ und $f=\langle J,K\rangle$. Das Symbol $K$ bezeichnet nur hier eine Achtform. Ein Risiko ist die unzulässige Annahme der Orthogonalität von $J$ und $K$. Exakt gilt

$$
Y_2=2J+K,\quad \|Y_2\|^2=4p+4f+q,\qquad
W=\|Y_2\|^2+\|2G+(U\wedge U-K)\|^2.
$$

Zum Test des Vorzeichens eignen sich $A=e_{1234}$, $C_2=e_{5678}$ und $B=e_{1257}\pm e_{3468}$. Hier ist $J=e_{12345678}$ und $K=\mp2J$. Der Block verschwindet für ein Vorzeichen und hat quadrierte Norm 16 für das andere. Alle fünf Eingangsmassen bleiben gleich.

Die Produkte mit $A$ werden nach den äußeren Indexmengen getrennt. In sechs Dimensionen ist das Produkt mit einer Zweiform eine Hodge-Paarung. Für eine Einsform reicht die orthogonale Zerlegung längs ihrer Achse, für Grad null ist es Skalarmultiplikation. Es folgen $p\le ac$ und $g\le a(d+e)$. Aus der Dreiviertelschranke und $D(Z)\le12\|Z\|^4/5$ folgen $5q\le9b^2$ und $5v\le9u^2$. Cauchy–Schwarz liefert $f^2\le pq$. Young liefert beide benötigten Aussagen mit demselben $v$,

$$
W\le6(p+g)+3v,\qquad W-(4p+4f+q)\le6g+3(v-q).
$$

| Teil des Beweises | Formalisierung |
|---|---|
| Zerlegung, Gradaddition, fehlende Blöcke | [FourGrade](../MAATSO10/FourGrade.lean) |
| Produkt mit einer Vierform auf sechs Achsen | [FourProduct](../MAATSO10/FourProduct.lean) |
| Genau zwei äußere Indizes und getrennte Energien | [FourSector](../MAATSO10/FourSector.lean), `separated` und `energy` |
| Alle sechs ursprünglichen Sätze | [CloudTwelfth](../MAATSO10/CloudTwelfth.lean) und [Transfer](../MAATSO10/Twelfth.lean) |
| Variierte Young-Gewichte und globale Anwendung | [CutWeights](../MAATSO10/CutWeights.lean), [TwelveProducts](../MAATSO10/TwelveProducts.lean), [TwelveResult](../MAATSO10/TwelveResult.lean) |

Die Lean-Objekte `J2` und `G2` enthalten bereits den Faktor zwei. `Twelfth.cuts` erhält daher `en J2 / 4`, `br J2 K / 2` und `en G2 / 4`. `cross` wird von `cuts` verwendet. `tight` und `region` liefern die beiden Grenzen, `threshold` und `challenge` die konkreten Folgerungen.

## 3. Gemeinsame Optimierung

Normiere zunächst $N=1$. Für $H\le h$ steigen beide rechten Seiten bei festem $u,b$ mit $H$. Die gemeinsame Schranke ist höchstens das Maximum des Minimums von

$$
A(u)=6(1-u)(h-u)+5.4u^2,\quad
B(u,b)=2(1-u)h+5.4u^2+(3.6h-1+u-3.6b)b.
$$

Für $0\le u\le u_0=(10.8h-1)/13.4$ wird $B$ durch den Wert beim freien Scheitel $b=(3.6h-1+u)/7.2$ nach oben abgeschätzt. Diese Funktion von $u$ ist konvex. Für $u_0\le u\le r$ liegt der Scheitel unter $2u-h$, daher genügt $G(u)=B(u,2u-h)$. Für die drei geprüften Fälle ist $G$ konkav mit $G'(r)>0$. Für $r\le u\le h$ genügen die Randwerte von $A$ wegen der Konvexität. Die Wahl von $r$ erfolgte explorativ nahe dem Schnittpunkt. Die exakten Kontrollrechnungen verwenden rationale Zahlen.

| $h$ | Trennpunkt $r$ | Maximum im skalaren Problem, gerundet |
|---:|---:|---:|
| 0.288 | 0.19482638 | 0.655095164 |
| 0.295 | 0.19902425 | 0.6751430 |
| 0.30707 | 0.20620829 | 0.70999718 |

Die unteren Vergleichswerte im [Prüfprotokoll](../logs/twelfth.txt) erhält man mit $u=r$, $b=2r-h$. Der Abstand zur jeweils zertifizierten Obergrenze ist kleiner als $2\cdot10^{-8}$. Das betrifft das gemeinsame skalare Problem. Die geometrische Erreichbarkeit wäre eine stärkere Forderung.

## 4. Schärfer durch getrennte Gewichte

Wähle $0<s\le t$ für den Zweierblock bzw. seinen orthogonalen Rest. Dieselben Daten liefern

$$
W\le 4(1+s)ac+4(1+t)a(d+e)
  +\tfrac95(1+1/t)u^2+\tfrac95(1/s-1/t)b^2 .
$$

Die Bedingung $s\le t$ stellt sicher, dass beim Einsetzen der oberen Schranke für $q$ das Ungleichheitszeichen erhalten bleibt. Mit $d'=d+e$ ist $H\ge b+2c+3d'$. Zur Gewichtswahl wurden die Verhältnisse $a/N$ und $b/u$ in 37 Rechtecke zerlegt. Bei festem Rechteck wählt der Beweis ein rationales Paar $(s,t)$. `cover` prüft alle Teilintervalle durch Multiplikation nichtnegativer Faktoren. Kein Quotient durch $u$ oder $N$ wird im Lean-Beweis gebildet. $11/5$ ist hinreichend. Eine optimale Konstante ist nicht bewiesen. Zwei disjunkte Blätter $\sqrt{1-h}e_{1234}+\sqrt h e_{5678}$ mit $H_4=2h$ geben $W/H_4=2(1-h)$, also eine untere Grenze zwei.

## 5. Auswirkung auf die globalen Schwellen

Für $R$ als Quadrat der global maximalen einfachen Überlappung folgt

$$
R\le0.44N\ \Longrightarrow\ P\ge1.966N^2.
$$

Die acht [positiven Kombinationen](../MAATSO10/TwelveProducts.lean) trennen $R/N$ bei $0,0.22,0.24,0.25,0.255,0.26,0.28,0.31,0.44$. Sie verwenden die Achsenbedingungen, den Dreischnitt, in sieben Bereichen den Vierschnitt und die Skalierung der einfachen Komponente. Die arithmetische Gegenprüfung verifiziert jeweils 67 Koeffizienten. Die Verbesserung nutzt auch die feinere Intervallwahl.

Für $v=1$, $\lambda=3$, $a_V=0.08355109347883612$, $b_V=0.14786264428575807$ ist die einfache Einheitsbahn genau die Grundmenge von $3(N-1)^2+a_VP+b_VC+KC^2$ für **$K\ge0.0351$**. Bei $M=6,g=3$ ist die Grundmenge im vollen Modell dieselbe Bahn mit schwerem Feld null für **$\kappa\ge1.1575$**. Die quadratische Ergänzung verläuft wie [zuvor](Eleven.md), mit neuem Trennpunkt $N=1.04$ für die Auswertung von $K_{\rm eff}=9\kappa/[8(36+\kappa N)]$. In Lean sind `constant`, `two_field` und `interval` bewiesen. Die exakten globalen Schwellen bleiben offen.

## 6. Was ein 5+5-Schnitt zusätzlich liefert

Jeder Term der Achtform enthält mindestens drei Indizes aus den letzten fünf Achsen. Durch Zählen und die einzelnen Kontraktionsschranken folgt

$$
W\le2\sum_{i=6}^{10}\tau_i(N-\tau_i)\le2NH_5-\tfrac25H_5^2 .
$$

[`five_profile` und `five`](../MAATSO10/TwelveChecks.lean) zeigen, dass dieser Test im vollständigen Achsenprofil bereits enthalten ist. Er verschärft den globalen Beweis dort nicht.

Eine zusätzliche **analytische** Kontrolle mit den Blockmassen nutzt $A$ auf den ersten fünf Achsen. Nun verschwinden auch $A\wedge C_2$ und damit alle Hauptterme unter Grad drei. Mit denselben Buchstaben für die neu gebildeten Fünferblöcke folgt $W\le6a(d+e)+3v\le3a(H_5-u)+5.4u^2$. Denn in fünf Dimensionen hat die Multiplikation einer Vierform mit einer Einsform Norm höchstens eins und $H_5-u\ge2(d+e)$. Für $N=1$, $b=0.2$, $a=0.8$, $c=d=e=0$ erlaubt die reine Summenformel $0.384$, die Blockformel höchstens $0.072$. Tatsächlich ist $Y$ bei diesen Blockdaten null. Ob das Beibehalten der Zusatzvariablen den globalen Wert verbessert, ist offen.

## 7. Gegenproben und negative Ergebnisse

Ein echtes Beispiel mit $N=1,W=0.71$ erhält man aus den zwei disjunkten Blättern aus Abschnitt 4 bei $h=(1-\sqrt{0.29})/2$. Dann sind $H_4=2h$, $u=h$, $D=1.42$, $P=2.13$ und $C=0$. Es ist energetisch ungefährlich. Für festes $W=0.71$ fand die lokale Suche keinen überlebenden negativen Kandidaten. Das ist kein Ausschluss.

Mit variablem $W$ erschien ein negativer skalarer Versuch. Bei $N=1$ lauteten die Werte

```text
tau = (0.7288 x4, 0.3195, 0.2797, 0.231, 0.196, 0.0293 x2)
r = 0.5532, z = 0.499, C = -2.376, D = 1.60159592, W = 0.9175
P = 2.28569184, H4 = 0.4856, u = 0.3073
(a,b,c,d,e) = (0.6927,0.13,0.1763,0.001,0), q = 0.0253
```

Nach Feldamplitude $39/40$ ergibt das bei $K=0.03$ ungefähr $-0.000240048$. Die getesteten Projektionen und beide Cloud-Schranken lassen diese Zahlen zu. **Die konkret vorgeschlagenen Blockdaten scheitern dennoch.**

Schreibe $B=\sum_{i=1}^4 f_i\wedge B_i$ in einer Orthonormalbasis des äußeren Viererraums. Bis auf den gemeinsamen Volumenfaktor des inneren Sechserraums ist $B\wedge B$ eine Zweiform auf dem Viererraum. Wähle dort den orthogonalen Normalrahmen dieser Zweiform. Dann bleiben nur die Paare 12 und 34. Mit $b_i=\|B_i\|^2$ und der Hodge-Paarung in Dimension sechs folgt

$$
q\le4(b_1b_2+b_3b_4)\le(b_1+b_2)^2+(b_3+b_4)^2\le b^2 .
$$

Das widerspricht $0.0253>0.0169$. Dieser zusätzliche Schritt ist analytisch, noch nicht in Lean. Er schließt nicht jede andere Blockverteilung bei identischem Spektrum aus. Bei der lokalen Suche mit dieser stärkeren Bedingung traten erneut negative numerische Punkte auf. Keiner wurde als Vierform oder als vollständig kompatibler Satz aller Zwischenwerte bestätigt. Die rationalen Kontrollen in [check_twelfth.py](../tools/check_twelfth.py) betreffen den explizit dokumentierten Versuch. Die numerische Suche liefert keine Beweisprämisse.

## 8. Herkunft und Reproduktion

Eingang `MAAT_Twelfth.zip`, SHA-256 `0a2258ac7090980d7a95da7a915de102d18b17d350ef6b8e6aebab2e0df89487`. Die von Christof übermittelte Cloud-Arbeit lieferte die Ausgangszerlegung, beide skalaren Abschätzungen und sechs Lean-Sätze. Der Originalcode lief erneut unter Lean 4.24.0, ebenso die 301 ganzen Koordinatenkontrollen. Die beiden Energieauswertungen aus der Vorlage wurden reproduziert. Das integrierte Modul verschiebt die sechs Axiomenabfragen in den gemeinsamen Audit.

Die [zwei stufenweisen Builds](../logs/primary.txt) verwenden die vorherigen 195 unveränderten Module und je zehn neu kompilierte Module. Der gemeinsame Stand enthält 806 überprüfte Abhängigkeitslisten einschließlich 79 neuer Abfragen. Keine unabhängige externe Begutachtung. [Rechenkontrolle](../logs/twelfth.txt) und [Projektanleitung](../README.de.md).

```sh
python3 -B tools/check_twelfth.py
python3 -B tools/check_fermion.py
sh tools/check.sh
```

Die Reinheitskontrolle verwendet NumPy, die rationale Kontrolle nur die Standardbibliothek. Die Eingangsdateien des Papers v1.1 bleiben unverändert.
