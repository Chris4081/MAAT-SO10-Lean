# Welche Zustände können eine hohe Zweiteilchenreinheit erreichen?

**24. Dezember 2026 · Christof Krieg** · [English](README.md) · [Projektübersicht](../README.de.md) · [Prüfanleitung](../verification/geometry/RUN.md)

Wir untersuchen vier Fermionen in zehn Orbitalen bei fester Einteilchenreinheit $p_1=7/54$. Im [Fünf-Paare-Modell](../Fermion/FreeL/README.de.md) ist $p_2=89/972$ erreichbar und optimal. Die neue Rechnung geht von den 210 komplexen Amplituden einer beliebigen Vierform aus. Sie gibt ein Kriterium dafür, wann der Zustand sicher unter $91/972$ liegt. Der [Beweis vom 25. Dezember](../research/tangent/README.de.md) liefert auf anderem Weg die stärkere allgemeine Grenze $972p_2<90{,}69808$. Das exakte Maximum ist offen.

## Wie funktioniert der Test?

Wir wählen eine gemeinsame Orthonormalbasis und teilen die zehn Orbitale in eine Vierer- und eine Sechsergruppe auf. Je nachdem, wie viele Orbitale der ersten Gruppe besetzt sind, zerfällt der normierte Zustand in fünf Teile $X=A+B+C+F+E$. Die Masse jedes Teils ist die Summe der Betragsquadrate seiner Amplituden. Die Dezimalwerte in der Tabelle sind exakt.

| Besetzte Orbitale der Vierergruppe | Teil | Masse | Mittelpunkt | Obergrenze |
|---:|:---:|:---:|---:|---:|
| 4 | $A$ | $a$ | 0,33465 | 0,33469 |
| 3 | $B$ | $b$ | 0,16940 | 0,16944 |
| 2 | $C$ | $c$ | 0,27145 | 0,27149 |
| 1 | $F$ | $d$ | 0,12630 | 0,12634 |
| 0 | $E$ | $e$ | 0,09820 | 0,09824 |

Für die äußeren Produkte schreiben wir kurz $AE=A\wedge E$ usw. Im äußeren Quadrat $X\wedge X$ ist der Anteil mit allen vier inneren Orbitalen $M=2AE+C^2+2BF$. Wir messen, wie stark $C^2$ in diese gemeinsame Richtung zeigt. Für $M\ne0$ ist $K=|\langle M,C^2\rangle|/\|M\|$. Für $M=0$ gilt $K=0$. Das Symbol $K$ bezeichnet hier eine Projektion. Die gleichnamige Kopplung im SO(10)-Modell hat eine andere Bedeutung.

* **Ein passender Schnitt genügt.** Erfüllt eine einzige Basis gleichzeitig die fünf einseitigen Obergrenzen und $K\le c$, folgt $972p_2\le90{,}99914$ für den ursprünglichen Zustand. [Cut16.one_cut](Cut16.lean) erlaubt beliebige unitäre Basiswechsel. Beide Reinheiten bleiben erhalten, die Massen und $K$ können sich ändern.
* **Am exakten Mittelpunkt** folgt mit $K\le c$ die stärkere Grenze $972p_2\le90{,}982606$. Wer dort mindestens 91 erreicht, braucht $K>1{,}00132c$. In der größeren Umgebung erzwingt ein solcher Wert in jedem passenden Schnitt $K>c$. Siehe [Cut16.at_center und outside](Cut16.lean).
* **Für beliebige Massen** gibt [KyFan16.threshold](KyFan16.lean) eine notwendige Bedingung für einen Wert ab 91. Für jede normierte Testmatrix $J$, die die Norm des mittleren Ausgangs ausschöpft, muss die [explizite obere Schranke](Master15.lean) mindestens $11/9$ betragen.

Es gibt keine Voraussetzung einer natürlichen Orbitalbasis, einer Paarstruktur oder eines stationären Zustands. Für reelle Eingangsdaten steht [Paper16.real_box](Paper16.lean) zur Verfügung.

## Was prüft Lean?

Die [ausgegebenen Satztypen und Definitionen](../verification/geometry/statements.txt) zeigen die Quantoren. Die Hilfsgrößen aus `High15.Data` müssen zum selben Zustand gehören. Der Beweis konstruiert sie.

| Schritt | Fundstelle |
|---|---|
| Koordinaten und Normierung | [Load16](Load16.lean) ordnet die aufsteigenden Vierertupel der Orbitale 0 bis 9 lexikographisch. [Density16](Density16.lean) prüft den Faktor $1/\sqrt{24}$, Positivität, Hermitizität und Spur eins. |
| Reinheiten | [Purity16](Purity16.lean) bildet die partielle Spur über geordnete Tensorplätze. [FockPurity16](FockPurity16.lean) und [Paper16.identity](Paper16.lean) liefern $W=\|X\wedge X\|^2=2-32p_1+36p_2$. Für die gewählte Einteilchenreinheit gilt $972p_2=58+27W$. |
| Vorzeichen | Die beiden weiteren Ausgänge sind $V=2BE+2CF$ und $Y=2CE+F^2$. [VTest16](VTest16.lean) wählt einen gemeinsamen Test für $V$. [VDrop16](VDrop16.lean) bewahrt die Vorzeichen der Beiträge $r,z$ mit $r+z=\|V\|$. Getrennte Beträge könnten eine Auslöschung verdecken. |
| Löschung und Projektionen | [DeletionFock16](DeletionFock16.lean) und [DeleteBlocks16](DeleteBlocks16.lean) zeigen $\|V\|^2+2\|Y\|^2\le(b+2c+3d+4e)^2/4$. [BF16](BF16.lean) koppelt die ersten beiden Ausgänge. [CFGeom16](CFGeom16.lean) vergleicht den Singulärrahmen von $J$ und den an $CE$ angepassten Rahmen. |
| Spektrum | [Paper16.universal](Paper16.lean) liefert die Existenz eines Hilfswerts. [KyFan16.maximum und measured](KyFan16.lean) identifizieren die Summe der beiden größten quadrierten Singularwerte von $J$, auch bei Entartung oder Rangverlust. |
| Gemeinsame Bedingungen | [Bridge16](Bridge16.lean) leitet die skalaren Voraussetzungen her. [Cases16.combined](Cases16.lean) ergänzt die getrennte Skalierung. [Box15](Box15.lean) verarbeitet die einseitigen Massenobergrenzen. |
| Basiswechsel | [Unitary16](Unitary16.lean) prüft die Isometrie, [Orbit16](Orbit16.lean) die Reinheiten und [Compress16](Compress16.lean) beide Richtungen der Umrechnung. [Cut16](Cut16.lean) bezieht das Ergebnis auf die ursprünglichen Amplituden. |

## Welche Gegenproben sind wichtig?

**Ist der untersuchte Bereich leer?** Die [Beispielfamilie](../verification/geometry/witness.py) hat 13 angegebene Amplituden und $K=0$. Die [zweite Kontrolle](../verification/geometry/verify_witness.py) berechnet die Massen und die beiden partiellen Spuren separat. Lean prüft in [Witness15](Witness15.lean) den Zwischenwertschritt aus den skalaren Formeln. Die konkrete Koordinatenrechnung ist extern. Am gesuchten Punkt gilt $64{,}32<972p_2<64{,}35$. Die Familie zeigt die Anwendbarkeit der Schranke, sagt aber wenig über ihre Schärfe.

**Reichen die alten Skalarbedingungen?** Datensatz 15A benötigt $y=\|Y\|=0{,}3286$. [Uniform16.no15A](Uniform16.lean) erzwingt unter den übrigen Daten einen kleineren Wert. Datensatz 15B erreicht in der [skalaren Rechnung](Challenge15.lean) rechnerisch 91,0092604 und besteht dort auch [gemeinsame Sektorskalierungen](Scaling15.lean). [SplitGeom16.no15B](SplitGeom16.lean) trennt den reinen und den gemischten Anteil von $C$. Damit folgt $y^2<0{,}3247^2$, während 15B $y=0{,}3282$ verlangt. Die Projektion auf die gemischten Zeilen bezieht sich auf das unnormierte $F$ und enthält den Faktor $0{,}559\cdot0{,}1263$. [Cases16.score15B](Cases16.lean) liefert unter den dort genannten Voraussetzungen $972p_2<90{,}947562$.

**Lässt sich jeder Zustand in den Massenbereich drehen?** Das [Beispiel mit drei Termen](../verification/geometry/RUN.md) hat genau $p_1=7/54$. Seine maximale Viererbesetzung beträgt $7/3$. Die Massenobergrenzen verlangen mindestens $2{,}5156$. Allerdings hat dieses Beispiel nur $972p_2=58$. Für einen globalen Beweis genügt es, die verbleibenden Zustände mit $W\ge11/9$ zu untersuchen.

Die [früheren Skalarrechnungen](../research/purity/README.de.md) und die [Matrixbibliothek](../ProjectionCompatibility/README.md) bleiben separat prüfbar. Die neue Bibliothek importiert nur eigene Module und Mathlib.
