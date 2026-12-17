# Die Normalrichtungen auf Seite 3

**In der Projektversion 0.2.0 bewiesen.** `uniform_normal` und `local_orbit` in [Positive.lean](../MAATSO10/Positive.lean) benötigen nur die Parameterbedingungen von Theorem 1. Für diesen Schritt werden weder die globale Hodge-Abschätzung noch die obere Schranke der Invariantenzählung verwendet.

## Welche Richtungen müssen geprüft werden?

Ist \(x\) ein nächster Bahnpunkt zu \(p=x+tY\) mit \(t>0\) und \(N(Y)=1\), dann genügt die untere Schranke

\[
V_0''(x)[Y,Y]\ \ge\ 2v^2\,\min\{4\lambda,\,8a-3|b|\}>0 .
\]

`change_nearest` und `change_hess` erlauben, \(x=ve_{1234}\) zu setzen. Die Existenz eines nächsten Punktes folgt aus der Kompaktheit der Bahn. Eindeutigkeit wird nicht vorausgesetzt.

## Die Tangentialanteile verschwinden

Sei \(E=e_{1234}\). Die Bedingung an den nächsten Punkt ist wegen
\(N(p-vE)=N(p)+v^2-2v\,p_{1234}\) ein Maximum der ersten Koordinate über den Basiswechseln von \(p\). Die [Drehung zweier Achsen](../MAATSO10/Plane.lean) mischt je eine Achse der ersten vier mit einer der übrigen sechs. Die Ableitung dieses Maximums nach dem Drehwinkel ist null. `tangent_zero` in [Tangent.lean](../MAATSO10/Tangent.lean) zeigt das Verschwinden jeder Komponente mit genau drei Indizes in der ersten Viererebene.

Somit gilt \(Y=rE+Z\), wobei \(r=Y_{1234}\), \(Z_{1234}=0\) und \(r^2+N(Z)=1\). Jeder nichtverschwindende Beitrag von \(Z\) hat höchstens zwei Indizes in der ersten Viererebene.

## Eine direkte Schranke für gemischte Richtungen

Seien \(A=Q_{\rm ord}(E)\) und \(L=Q_{\rm ord}(Z)\) die Matrizen auf **geordneten** Paaren. Mit \(R\) als Zeilenprojektion auf Paare in der ersten Viererebene und \(s=\|RL\|_F^2\) ergibt die [Projektorrechnung](../MAATSO10/Projector.lean)

\[
 A^2L=4RL,\qquad ALA=0,\qquad
 \operatorname{tr}(A^2L^2)=4s,\qquad
 |\operatorname{tr}(L^2A)|\le 2s .
\]

Die letzte Schranke folgt durch Cauchy-Schwarz, siehe [TraceBound.lean](../MAATSO10/TraceBound.lean). Jedes geordnete Quadrupel hat sechs mögliche Indexpaare. Für die auftretenden Komponenten ist höchstens eines davon vollständig in der ersten Viererebene enthalten. Die [Summe über die sechs Wahlen](../MAATSO10/Weights.lean) liefert \(6s\le24N(Z)\).

Mit den Normierungsfaktoren des Papers wird die [exakte zweite Ableitung](../MAATSO10/Curvature.lean)

\[
V_0''(vE)[Y,Y]=
2v^2\left[4\lambda r^2+
 a\left(12N(Z)-s\right)+
 b\,\frac38\operatorname{tr}(L^2A)\right].
\]

Der quartische Beitrag in der Klammer ist mindestens \(8aN(Z)\), der kubische mindestens \(-3|b|N(Z)\). Zusammen mit \(r^2+N(Z)=1\) ergibt sich die angegebene Schranke. Sie gilt auch für Linearkombinationen der Sektoren.

## Vom Hessetensor zur Umgebung

`stationary_P` verwendet das Verschwinden der ersten Ableitungen von \(2D\) und der äußeren Quadratnorm an ihren Nullstellen. `stationary_V` nutzt zusätzlich den radialen Term und `orbit_dc`. Diese Argumentation schließt eine Abhängigkeit von der globalen Ungleichung aus.

[Die Taylorentwicklung](../MAATSO10/Taylor.lean) ist für das Polynom exakt. [Local.lean](../MAATSO10/Local.lean) kontrolliert den kubischen und quartischen Rest gleichmäßig auf dem Produkt aus kompakter Bahn und Einheitssphäre. Daraus folgt die lokale Nichtnegativität von \(V_0\) um jeden Bahnpunkt. Die vollständige Eigenwerttabelle und die Irreduzibilität aller Sektoren werden dabei nicht als Sätze beansprucht.
