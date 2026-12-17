# Warum das äußere Quadrat durch den Defekt beschränkt ist

Das Ziel ist die Ungleichung auf Seite 5 der Version 1.1. Die formale Aussage `quartic_bounds` gilt für **jedes** reelle Feld mit 210 Koordinaten, ohne Annahme über Norm, Rang oder Zerlegbarkeit.

\[
  P(X)=2D(X)-\|X\wedge X\|^2,\qquad P(X)\ge D(X)\ge0.
\]

Die Identität ist in [Exterior.lean](../MAATSO10/Exterior.lean) und die Nichtnegativität von \(D\) in [Defect.lean](../MAATSO10/Defect.lean) bewiesen. Dieser Text erklärt den verbleibenden Schritt `wedge_le_defect`. Er ersetzt im Beweis die orthogonale Normalform einer Zweiform auf der Neunerebene durch eine Rechnung mit den Erzeugungs- und Vernichtungsoperatoren der äußeren Algebra.

## 1. Zwei Arten, die Basis zu zählen

[CAR.lean](../MAATSO10/CAR.lean) arbeitet mit Funktionen auf den Teilmengen der zehn Achsen. Die Basis ist orthonormal. `put i` fügt die Achse \(i\) ein, `take i` entfernt sie. Das Vorzeichen ist \((-1)^r\), wobei \(r\) die Anzahl bereits vorhandener kleinerer Achsen ist. Ist die Operation unmöglich, ist das Ergebnis null. Für \(p_i=\mathrm{put}_i\) und \(q_i=\mathrm{take}_i\) beweist Lean unter anderem

\[
 p_i^*=q_i,\qquad p_iq_j+q_jp_i=\delta_{ij}I,\qquad q_iq_j=-q_jq_i.
\]

[Frame.lean](../MAATSO10/Frame.lean) zählt entweder die vorhandenen Achsen über \(\sum_i p_i q_i\) oder die fehlenden über \(\sum_i q_i p_i\). Die Summe beider Operatoren ist \(10I\). Eine Achtform hat also genau zwei fehlende Achsen. Die geordneten Tensoren werden durch wiederholtes Einfügen rekonstruiert. Die Division durch die jeweilige Anzahl der Achsen wird bei jedem Schritt überprüft.

## 2. Die Schätzung mit dem Faktor zwei

Sei \(\omega_{ij}=-\omega_{ji}\) mit \(w=\frac12\sum_{ij}\omega_{ij}^2\). Setze
\[
  M=\tfrac12\sum_{ij}\omega_{ij}q_iq_j,\qquad
  L=M^*,\qquad R_i=\sum_j\omega_{ij}p_j.
\]
[PairOps.lean](../MAATSO10/PairOps.lean) beweist in `commutator` die genaue Identität
\[
 \|Mx\|^2+\sum_i\|R_i x\|^2=\|Lx\|^2+w\|x\|^2 .
\]
Fehlen bei \(x\) genau drei Achsen, gilt \(L^2x=0\). Die Identität für \(Lx\) und Cauchy-Schwarz ergeben
\[
 \|Lx\|^4=|\langle MLx,x\rangle|^2
 \le w\|Lx\|^2\|x\|^2 .
\]
Der Nullfall wird separat behandelt. Einsetzen liefert \(\|Mx\|^2\le2w\|x\|^2\). Weiter zeigt [PairBound.lean](../MAATSO10/PairBound.lean), dass jede Achtform \(Y\) als \(M\,\mathrm{vol}\) geschrieben werden kann und dabei \(w=\|Y\|^2\) gilt. Hier bezeichnet \(\mathrm{vol}\) die volle Einheitsform.

## 3. Übergang zum Feld des Papers

Sei \(W=X\wedge X\), \(W_i=p_i q_i W\) und \(t_i=T_{ii}\). Die Abbildung
\[
 A_i=\tfrac16\sum_{abc}X_{iabc}q_a q_b q_c
\]
kommutiert mit \(M\), weil sie jeden Zweierblock über drei Faktoren bewegt. \(A_i\,\mathrm{vol}\) hat Normquadrat \(t_i\). Für die Darstellung von \(W_i\) aus Schritt 2 folgt daher
\[
 \|A_i W_i\|^2\le2\|W_i\|^2 t_i,\qquad
 \|p_i X\|^2=N-t_i,\qquad \sum_i\|W_i\|^2=8\|W\|^2.
\]

[Array3](../MAATSO10/Array3.lean), [Array4](../MAATSO10/Array4.lean) und [Array8](../MAATSO10/Array8.lean) prüfen den Übergang für die ursprünglichen alternierenden Komponenten. [WeightsF](../MAATSO10/WeightsF.lean) prüft insbesondere den Faktor \(8!=40320\). Die drei Operatoren in \(A_i\) stehen hier in der im Code verwendeten Reihenfolge.

## 4. Aufsummieren

Für \(m_i=\langle A_iW_i,p_i X\rangle\) ergibt Cauchy-Schwarz mit quadratischer Ergänzung
\[
 m_i \le \tfrac14\|W_i\|^2+2t_i(N-t_i).
\]
[Portion.lean](../MAATSO10/Portion.lean) beweist diese Abschätzung. [Total.lean](../MAATSO10/Total.lean) zeigt mit den Vorzeichen aller vier Vertauschungspositionen und der bereits geprüften Shuffle-Formel, dass \(\sum_i m_i=4\|W\|^2\). Folglich
\[
 4\|W\|^2\le 2\|W\|^2+2\sum_i t_i(N-t_i).
\]
In einer orthonormalen Eigenbasis von \(T\) ist die letzte Summe genau \(D\). Die Invarianz beider Seiten erlaubt die Rückkehr zur ursprünglichen Basis. Dies schließt den Beweis einschließlich \(X=0\).

Die optionale Aussage `HodgeTransfer` über eine bestimmte Normalform wird auf diesem Weg nicht benötigt. Keiner der Schritte setzt ein numerisches Testfeld oder eine statistische Annahme voraus.
