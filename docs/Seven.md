# Die siebte Bedingung und der Ausschluss des zweiten Tupels

**Nachtrag** · Die [zehnte Bedingung](Ten.md) schließt das Tupel mit $r=0.56$ aus. Die folgenden Angaben dokumentieren den früheren Stand.

**19. Dezember 2026 · Lokaler Forschungszweig** · [Vorheriger Stand](Six.md) · [Lean-Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt) · [Rechenkontrollen](../logs/seven.txt)

**Fortsetzung** · Dieser Bericht dokumentiert den Stand `0bc5c44`. Die [neunte Bedingung](Nine.md) schließt auch das hier noch offene Tupel mit $P=2$ aus und verschärft die globalen Schranken.

## Ergebnis

Die siebte Bedingung von Maatis Cloud gilt für jede reelle Vierform in zehn Dimensionen. Die ursprünglichen sechs Bedingungen, die zusätzliche Projektion und die neuen Spektralschranken gelten für denselben global nächsten Punkt der einfachen Einheitsbahn. Die Wahl muss nicht eindeutig sein.

Clouds neues Tupel hat $N=1$, $r=9/20$, $q=319/400$, $P=17/10$, $C=-2$ und $z=3/4$. Es erfüllt die sieben skalaren Bedingungen. Zwei weitere Abschätzungen schließen eine Realisierung als Vierform aus.

| Verwendete Daten | Notwendige Untergrenze für $P$ | Lean |
|---|---:|---|
| Nur $N=1$ und $r=9/20$ | $55/32=1.71875$ | [`excludes_second`](../MAATSO10/EightGeometry.lean) |
| Zusätzlich $\lvert z\rvert=3/4$ | $38111/20000=1.90555$ | [`projected_second`](../MAATSO10/ProjectionFloor.lean) |

Die erste Untergrenze übertrifft $17/10$ bereits um $3/160$. Sie gilt unabhängig von der Wahl des Vorzeichens, des Hilfswerts $z$ und des kubischen Invariants.

Für $v=1$, $\lambda=3$, $a=0.08355109347883612$, $b=0.14786264428575807$ gelten zudem die [neuen globalen Sätze](../MAATSO10/EightResult.lean).

* **Konstantes $K$**. Für $K\ge0.04147$ ist die einfache Einheitsbahn genau die Menge aller globalen Minima.
* **Zweifeldmodell mit $M=6$, $g=3$**. Für $\kappa\ge1.376$ ist dieselbe Bahn bei $Y=0$ genau die Menge aller globalen Minima. Bei der Schwelle tritt ein zusätzlicher Minimierer auf, daher gilt
  $0.76453729957994237228<\kappa_{\mathrm{C}}\le\kappa_*<1.376$.

Beides sind hinreichende Schranken für das statische Modell. Die exakten globalen Schwellen bleiben offen. Die Aussagen über das ursprüngliche Paper und die frühere negative Vorhersage für die starke Kopplung bleiben unverändert.

## 1. Projektion mit kontrolliertem Vorzeichen

Schreibe $n=N(X)$, $p=P(X)$, $c=C(X)$. Für ein global nächstes einfaches Einheitsblatt $e$ sei $r=\langle X,e\rangle$, $Z=X-re$ und $q=N(Z)=n-r^2=d^2$. Nach [`best_simple`](../MAATSO10/SixGeometry.lean) ist $r$ die größte absolute Paarung mit einem einfachen Einheitsblatt.

Die Größe $z$ darf bei einem gegebenen Paar $(X,e)$ nicht frei angepasst werden. In [`normalZ`](../MAATSO10/SevenGeometry.lean) ist $z=\epsilon\,2\langle U(Z),e\rangle$ mit $U=\nabla C/6$ und $\epsilon=-1$ für $c<0$, sonst $\epsilon=1$. So bleibt das ursprüngliche Vorzeichen im Potential erhalten. Setze $c_Z=\epsilon C(Z)$. Aus der kubischen Entwicklung folgt $|c|=c_Z+3rz$.

Im Normalrahmen bezeichne $s_j$ die Summe der Quadrate der Restkoeffizienten mit $j$ inneren Indizes. Das Fehlen von Tangential- und Referenzkomponente lässt nur $j=0,1,2$ übrig. In den geordneten Koordinaten ist $s_2=\mathrm{weight2}/4$, $s_1=\mathrm{interior}-2s_2$, $s_0=q-s_1-s_2$. Der Faktor vier berücksichtigt die beiden möglichen Anordnungen jedes der beiden Indexpaare. Die [Projektionsrechnung](../MAATSO10/SevenProjection.lean) ergibt $|z|\le s_2$.

Wegen $\langle Z,e\rangle=0$ ändert das Abziehen der $e$-Komponente von $U(Z)$ das Skalarprodukt mit $Z$ nicht. Cauchy–Schwarz auf dem verbleibenden Vektor und Eulers Identität liefern die Bessel-Abschätzung

$$
 c_Z^2+qz^2\le4q N(U(Z)),\qquad 56N(U(Z))\le85D(Z).
$$

Dieser Beweis teilt nie durch $\sqrt q$. Für $q=0$ gilt $Z=0$, somit $z=c_Z=c=0$. Der Lean-Satz deckt diesen Randfall explizit ab.

## 2. Kontrolle des äußeren Quadrats

Sei $W(A)=\|A\wedge A\|^2$. Aus den vorhandenen Zerlegungen von $D$ und $P$ sowie $P=2D-W$ folgt für ein reelles $k$

$$
 W(te+Z)=4s_0t^2-kt+W(Z),\qquad
 D(re+Z)=D(Z)+r^2(8s_0+6s_1+4s_2).
$$

Mit $W(-4re/3+Z)\ge0$ lässt sich der ungerade Term beseitigen. Das ergibt unmittelbar Clouds Young-Abschätzung

$$
 W(X)\le \tfrac73\,4r^2s_0+\tfrac74 W(Z).
$$

Mit $4W(Z)\le3D(Z)$ folgt der [skalare Transfer](../MAATSO10/SeventhScalar.lean). [`seven_nearest`](../MAATSO10/SevenGeometry.lean) überträgt ihn auf das ursprüngliche Feld

$$
 \boxed{77[(|c|-3rz)^2+qz^2]\le
 680q[p-\tfrac{20}3r^2q-\tfrac43r^2z].}
$$

Für das alte Tupel $(n,r,q,p,|c|)=(1,3/5,16/25,2,2)$ ist die Differenz der linken und rechten Seite nach Division durch 77 mindestens $28834112/359445625>0$. Damit entfällt das Tupel für jedes $z$.

## 3. Die zusätzliche Spektralinformation

Seien $t_1\ge\ldots\ge t_{10}$ die Eigenwerte des Einteilchentensors $T$. Es gilt $0\le t_i\le n$, $\sum t_i=4n$ und $D=4n^2-\sum t_i^2$. Über die erste Dreiergruppe und die erste Fünfergruppe in einer orthonormalen Eigenbasis erhält man

$$
 \boxed{t_1+t_2+t_3\le2n+r^2,\qquad
 t_1+t_2+t_3+t_4+t_5\le3n+r^2.}
$$

* Bei drei Achsen können nur Komponenten mit allen drei Indizes mehr als zweimal beitragen. Die entsprechende Dreifachkontraktion hat Norm höchstens $r$.
* Bei fünf Achsen können nur die fünf vollständig in der Fünferebene liegenden Viererkomponenten mehr als dreimal beitragen. Jede Vierform auf dieser Fünferebene ist einfach. Lean führt dafür [vier ebene Drehungen](../MAATSO10/FiveRotation.lean) aus. Nach jeder Drehung ist ein weiteres Koeffizientenquadrat in der Hauptkomponente enthalten. Die übrigen noch benötigten Komponenten bleiben erhalten. Am Ende ist die gesamte Masse höchstens $r^2$.

[`spectrum_caps`](../MAATSO10/OccupancyFive.lean) verwendet nur die gemeinsame globale Maximalität. Die Eigenbasis muss die beste einfache Richtung nicht enthalten.

Für $r^2\le\alpha n$ bilden die neun Differenzen $t_i-t_{i+1}$, der kleinste Eigenwert, $n-t_1$ und die beiden Differenzen aus den obigen Summengrenzen dreizehn nichtnegative Größen. Mit $n=\sum t_i/4$ ist $D-\beta n^2$ eine quadratische Form in zehn Variablen. Eine lineare Optimierung lieferte Kandidaten für Darstellungen als positive Summen von Produkten dieser dreizehn Größen. Die Koeffizienten wurden rational rekonstruiert und die [Identitäten in Lean](../MAATSO10/SpectralProducts.lean) ausmultipliziert. Eine zweite Rechnung prüft jeden der 55 Koeffizienten mit rationaler Arithmetik.

| $\alpha$ | $\beta$ | Anzahl Produkte | Folgerung aus $4P\ge5D$ |
|---:|---:|---:|---|
| $1/4$ | $11/8$ | 53 | $P\ge55n^2/32$ |
| $3/10$ | $33/25$ | 54 | $P\ge33n^2/20$ |

Diese beiden Implikationen bilden [`eighthBound`](../MAATSO10/EightGeometry.lean). Die Wahl der Schnitte erfolgte nach Exploration. Ihre Gültigkeit benötigt weder eine Annahme über den numerischen Optimierer noch eine Realisierbarkeit allgemeiner Eigenwertlisten.

## 4. Wiederverwendung des Projektionswerts

Dieselbe quadratische Identität für $W$ lässt sich bei $t=-3r$ auswerten. Aus der Nichtnegativität folgt $W(X)\le16r^2s_0+4W(Z)/3\le16r^2s_0+D(Z)$. Zusammen mit der Zerlegung von $D$ ergibt sich

$$
 P(X)\ge D(X)+4r^2(3|z|-2q).
$$

Dabei liefert $|z|\le s_2$ den letzten Schritt, und $s_1\ge0$ lässt einen weiteren nichtnegativen Term weg. Bei $4r^2\le n$ kann $D(X)$ durch $11n^2/8$ ersetzt werden. [`joint_small`](../MAATSO10/ProjectionFloor.lean) verbindet beide Rechnungen.

## 5. Globale Übertragung und verbleibende Grenze

Für $P>0$ erzwingt nichtpositive Energie nach quadratischer Ergänzung $P<1.65n^2$ in beiden neuen Parameterbereichen. Die zweite Spektralschranke erzwingt dann $r^2>0.3n$. Aus $8r^2(n-r^2)\le P$ folgt zunächst $r^2\ge0.7n$, aus dem radialen Term weiter $r>0.81$. In diesem Bereich zerlegt [`cost`](../MAATSO10/EightCost.lean) die verbleibende Ungleichung mit drei rationalen Hilfskoeffizienten in Quadrate. Die bereits geprüften Sonderfälle für $P=0$ schließen den Beweis.

Der globale Beweis benutzt die neue Spektralinformation, die fünfte Bedingung und weitere Teile der früheren sechs Bedingungen. Die siebte Bedingung ist für den ersten Ausschluss wesentlich. Die neuen globalen Grenzen kommen ohne ihren zusätzlichen Bessel-Term aus.

Bei $K=0.03$ bleibt die Lücke bestehen. Für $n=1$, $r=9/20$, $q=319/400$, $C=-2$, $z=3/4$ variiere allein $P$.

| $P$ | Sieben Tests | Dazu Spektraltest | Dazu gemeinsame Untergrenze aus Abschnitt 4 |
|---:|:---:|:---:|:---:|
| 1.7 | ja | nein | nein |
| 1.8 | ja | ja | nein |
| 2 | ja | ja | ja |

[`projected_obstruction`](../MAATSO10/ProjectionFloor.lean) beweist für die letzte Zeile negative skalare Energie $-0.0086231016138439$. Ob diese Daten überhaupt gemeinsam an einer Vierform auftreten, ist offen. Eine Lösung des [Polynomproblems bei 0.03](../MAATSO10/FixedShape.lean) würde weiterhin genügen.

## 6. Prüfung und Herkunft

Christof Krieg übermittelte `MAAT_Seventh.zip` von Maatis Cloud mit `Seventh.md` und `SeventhFinal.lean`. Die Originaldatei wurde separat kompiliert. Die übernommene Lean-Datei behält alle vier Beweise bei. Die vier Axiomenabfragen stehen im gemeinsamen Audit. Codex ergänzte die geometrischen Beweise, Spektralabschätzungen, stärkeren globalen Sätze und Gegenproben.

| Eingabe | SHA-256 |
|---|---|
| MAAT_Seventh.zip | `2f2c826b1fbf8691afa447a47c1c701b1ce48b6246a23c59bd67af62bc897eb4` |
| Seventh.md | `2b0d807fd59ffe5eafa41d9fe1d433c91f2aa6cc38176f49ef93476999a26cf0` |
| SeventhFinal.lean | `b324eac6837b89dee6cc84613bf3011bf53443385b2293f42a5662a4e6fe5c0b` |

Der [Datencheck](../tools/check_seven.py) wertet $P+0.30C^2-1.77|C|$ direkt aus den 2.048 CSV-Zeilen aus. 1.938 Abschlüsse waren als erfolgreich markiert. Kein Wert unterschritt $-10^{-9}$. Der kleinste Wert betrug rund $-5.92\cdot10^{-15}$. Die CSV enthält keine Endkoordinaten. Für die [Nachsuche](../tools/retry_seven.py) wurden deshalb die Startpunkte der 110 markierten Läufe und der vier auffälligen positiven Ergebnisse rekonstruiert. 21 BFGS-Läufe meldeten erneut Probleme. Ein zusätzlicher L-BFGS-B-Lauf je normiertem Endpunkt dieser 21 Fälle meldete jeweils Erfolg. Die [vollständigen Kontrollzahlen](../logs/seven.txt) bleiben explorativ.

~~~sh
sh tools/check.sh
python3 -B tools/check_seven.py
~~~

Die optionalen Datenprüfungen benötigen die ursprüngliche CSV aus Clouds ZIP. Die Nachsuche verwendet zusätzlich NumPy und SciPy.

~~~sh
python3 -B tools/check_seven.py /path/to/shape.csv
python3 -B tools/retry_seven.py /path/to/shape.csv
~~~

Der damalige Stand umfasste zwei stufenweise Builds mit Lean 4.24.0, getrennten Ausgabeverzeichnissen und gemeinsamer Werkzeugkette. Beide übernahmen die 142 bisherigen Fachmodule aus dem jeweiligen Stand `e1b74ff` und ergänzten zehn weitere. Damals wurden 446 Axiomenabfragen geprüft. Der [aktuelle Prüfbericht](../logs/primary.txt) umfasst auch die späteren Erweiterungen. Für die geometrischen Sätze sind die Hypothesen zusätzlich in den [Satztypen](../logs/statements.txt) nachzulesen. Eine unabhängige Begutachtung steht aus.

Die ursprünglichen Quellen des Papers bleiben unverändert. Dieses Ergebnis gehört zum lokalen Forschungszweig.
