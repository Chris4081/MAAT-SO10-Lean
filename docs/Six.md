# Die sechste Bedingung und die globalen Grundzustände

**Nachtrag** · Die [zehnte Bedingung](Ten.md) schließt das Tupel mit $r=0.56$ aus. Die folgenden Angaben dokumentieren den früheren Stand.

**Fortsetzung** · Auf [Projektion und Spektrum](Seven.md) folgt der Bericht zur [neunten Bedingung](Nine.md). Dieser verbessert die folgenden Grenzen auf $\kappa_*<1.256$ und $K\ge0.038$.

**19. Dezember 2026 · Lokaler Forschungszweig** · [Satztypen](../logs/statements.txt) · [Axiome](../logs/axioms.txt) · [Rechenkontrolle](../logs/six_fractions.txt) · [Suche](../logs/six_search.txt)

## Ergebnis und Reichweite

Fixiert sind $v=1$, $\lambda=3$, $a=0.08355109347883612$ und $b=0.14786264428575807$. Für das Zweifeldmodell gelten außerdem $M=6$ und $g=3$. Alle endlichen Dezimalzahlen in den Lean-Sätzen stehen für exakte rationale Zahlen über $\mathbb R$.

| Gegenstand | Reichweite der Prüfung | Lean |
|---|---|---|
| Sechste Bedingung | Für jede reelle Vierform und jedes global nächste Element der einfachen Einheitsbahn | [`six_nearest` und `best_simple`](../MAATSO10/SixGeometry.lean) |
| Übergebener Transfer | Für alle $\kappa\ge33/20$ im vollen Zweifeldmodell, einschließlich $P=0$ | [`six_ground`](../MAATSO10/SixResult.lean) |
| Neue Obergrenze | $\kappa_*<1.62236$. Für alle $\kappa\ge1.62236$ minimiert genau die einfache Einheitsbahn mit schwerem Feld $Y=0$ | [`interval` und `two_field`](../MAATSO10/SixLimit.lean) |
| Konstantes $K$ | Für alle $K\ge0.048587$ minimiert genau die einfache Einheitsbahn. Ein separater Beweis gilt für $K=0.05$ | [`constant`](../MAATSO10/SixLimit.lean), [`fixed_005`](../MAATSO10/SixResult.lean) |
| Konstantes $K=0.03$ | Offen im Feldraum. Die sechs skalaren Bedingungen reichen nachweislich nicht aus. Eine zusätzliche hinreichende Ungleichung ist formuliert | [`six_insufficient_003`](../MAATSO10/SixResult.lean), [`fixed_003_of_shape`](../MAATSO10/FixedShape.lean) |

Die Zahlen beziehen sich auf das statische Potential. Für den konstanten Koeffizienten lautet es

$$
\widehat V_K(X)=3(n-1)^2+a p+b C(X)+K C(X)^2,\quad n=N(X),\quad p=P(X).
$$

Beim [exakten Minimieren über das schwere Feld](../MAATSO10/HeavyReduction.lean) tritt an die Stelle von $K$ die Funktion $K_\kappa(n)=9\kappa/[8(36+\kappa n)]$. Sie kann bei großem $n$ beliebig klein werden. Beide Aussagen werden getrennt bewiesen. Aus der [Übergangsregel](../MAATSO10/ThresholdLaw.lean) folgt die strikte Grenze, weil an der Schwelle ein weiterer Grundzustand auftritt. Der aktuelle Bereich ist

$$
0.76453729957994237228 < \kappa_{\mathrm{C}}\le\kappa_*<1.62236.
$$

Die Gleichheit der Cayley-Schwelle und der globalen Schwelle bleibt offen. Der frühere Test der starken Kopplung bleibt von dieser Rechnung unberührt.

## Warum das Maximum wirklich global ist

[`nearest_exists`](../MAATSO10/Nearest.lean) minimiert den quadratischen Abstand auf der kompakten Bahn einfacher Einheitsvierformen. Sei $x$ ein solcher Minimierer und $r=\langle X,x\rangle$. Zu jedem Bahnelement $z$ gehört auch $-z$ zur Bahn. Wegen $N(X-z)=n+1-2\langle X,z\rangle$ gilt daher

$$
|\langle X,z\rangle|\le r,\qquad
N(X-rx)\le N(X-tz)\quad (t\in\mathbb R).
$$

[`best_simple`](../MAATSO10/SixGeometry.lean) beweist beide Aussagen. Der Beweis benötigt keine Eindeutigkeit. [`six_nearest`](../MAATSO10/SixGeometry.lean) liefert für dasselbe $r$ und $d^2=N(X-rx)$ alle sechs Bedingungen

$$
\begin{aligned}
n &= r^2+d^2, & 5nd^2&\le4p,\\
8r^2d^2&\le p, & |C|&\le3rd^2+5.59d^3,\\
7\max(0,|C|-3rd^2)^2&\le85d^2(p-8r^2d^2),&
5n(2n-4r^2)&\le4p.
\end{aligned}
$$

**Gegenprobe.** Für $X=e_{5678}$ verschwinden die Projektion auf $e_{1234}$ und die tangentialen Komponenten in diesem Rahmen. Mit $r=0$, $n=1$, $p=0$ würde die sechste Bedingung $10\le0$ verlangen. Das wirkliche Maximum ist $1$. [`wrong_frame`](../MAATSO10/SixChecks.lean) prüft den fehlerhaften Ansatz direkt an einer Vierform.

## Beweis der sechsten Bedingung

Sei $E$ die von den vier größten Eigenwerten von $T$ bestimmte Viererebene, mit beliebiger orthonormaler Wahl bei Entartung. Sie muss keine beste einfache Approximation liefern. Setze $H=4n-\mathrm{tr}_E T$, $x_0=X_{1234}^2$ im Eigenrahmen und bezeichne mit $w$ die Summe der Koeffizientenquadrate mit genau einem äußeren Index.

1. [Dreifachkontraktion](../MAATSO10/Triple.lean). Jeder der vier Kontraktionsvektoren ist senkrecht zu den drei verwendeten Achsen. Eine explizite orthogonale Spiegelung ergänzt diese Achsen durch den normierten Vektor mit geeigneter Vorzeichenwahl. Die globale Maximalität beschränkt seine quadrierte Länge durch $r^2$. Der Nullvektor ist gesondert behandelt.
2. [Zählung](../MAATSO10/Occupancy.lean). Die Summe $S$ der vier quadrierten Längen enthält $x_0$ viermal und die Terme von $w$ einmal. Lean zählt mit den Besetzungsprojektionen der äußeren Algebra und benutzt direkt $H\ge 2n-S+2x_0$. Das vermeidet einen separaten Hilfsparameter $w$. Es gilt $S\le4r^2$.
3. [Spektrum](../MAATSO10/SixGeometry.lean). Aus $0\le t_i\le n$, $\sum t_i=4n$ und der Sortierung folgt $D=\sum_i t_i(n-t_i)\ge nH$. Mit [`quartic_five_fourths`](../MAATSO10/SharpWedge.lean) erhält man sogar

$$
5n(2n-4r^2+2x_0)\le4p.
$$

Weglassen des nichtnegativen Zusatzterms gibt die angefragte Aussage. Bei $r^2<n/3$ ist sie stärker als $5n(n-r^2)\le4p$. Die [fünfte Bedingung](../MAATSO10/Residual.lean) gilt in dem zu $x$ gehörigen Normalrahmen. Die gemeinsame Übertragung verwendet die Invarianz von $N,P,C$ und des Skalarprodukts.

## Verschärfung mit einer Tangente

Der übergebene [skalare Beweis](../MAATSO10/Sixth.lean) verwendet die fünfte und sechste Bedingung und die Kubikschranke. Die [neue Abschätzung](../MAATSO10/SixTangent.lean) nutzt die fünfte Bedingung zusätzlich vor der quadratischen Ergänzung. Setze $R=r^2$, $s=n-R$, $r_0=0.46125$, $u_0=0.582$. Aus $(r-r_0)^2\ge0$ und $(\max(0,|C|-3rs)-u_0s)^2\ge0$ folgt für $s>0$

$$
|C|\le \left(\frac{3r_0+u_0}{2}+\frac{3R}{2r_0}\right)s+
\frac{85}{14u_0}(p-8Rs).
$$

Bei $s=0$ gilt die Ungleichung direkt. Schreibe $bC=(b-\delta)C+\delta C$ mit $\delta=0.00429$. Der erste Teil geht in die quadratische Ergänzung ein, der zweite wird mit der Tangente nach unten abgeschätzt. Die Konstanten sind nach numerischer Exploration gewählt und anschließend als rationale Zahlen zertifiziert.

Wäre die Energie bei $p>0$ nicht positiv, ergäbe die erste quadratische Ergänzung $n\le1.2$ und $p<1.399n^2$. Mit den Bedingungen drei und sechs bleiben $0.2202n\le R\le0.226n$ oder $R>0.7225$. Im ersten Intervall liefert `small` einen positiven Rest aus der Tangente, der sechsten Bedingung und quadratischen Ungleichungen. Für großes $R$ genügen $r>0.85$, $K\ge0.048$ im verbleibenden Bereich und das Polynom `Sixth.near`. Der Fall $P=0$ folgt gesondert aus $D=C=0$ und der Charakterisierung der Einheitsbahn.

## Wo die sechs Bedingungen scheitern

Die folgenden Zahlen sind exakte Gegenbeispiele **zur Aussage über frei wählbare Skalare**. Für keines wurde eine Vierform mit diesen Daten konstruiert. Für die letzten beiden Zeilen ist $n=r^2+d^2$ und $p=5n(2n-4r^2)/4$.

| Test | $r$ | $d$ | $p$ | $C$ | Energie, gerundet |
|---|---:|---:|---:|---:|---:|
| Erste fünf, $K=0.05$ | 0.28 | 0.96 | 1.2 | −1.5 | −0.00903265 |
| Alle sechs, $K=0.03$ | 0.6 | 0.8 | 2 | −2 | −0.00862310 |
| Alle sechs, $\kappa=1.62234$ | 0.46124363 | 0.86723438 | wie oben | −1.47786401 | −0.000000291 |
| Alle sechs, $K=0.048586$ | 0.4610512 | 0.86691495 | wie oben | −1.47771462 | −0.000001084 |

Die sechste Bedingung schließt die erste Zeile aus. Die letzten zwei Zeilen begrenzen, wie viel eine weitere Optimierung derselben sechs Bedingungen noch leisten kann. Sie erhöhen die bekannte Untergrenze der physikalischen Schwelle nicht. [Lean-Kontrollen](../MAATSO10/SixChecks.lean) · [Grenzbeispiele](../MAATSO10/SixLimit.lean) · [Rationale Nachrechnung](../tools/check_six.py).

## Offene Aufgabe bei 0.03

[`fixed_003_region`](../MAATSO10/SixLimit.lean) schränkt jede mögliche Gegenkonfiguration außerhalb der Bahn mit $\widehat V_{0.03}\le0$ auf $0.753<N<1.247$, $0<P<2.181$ und $C<0$ ein. Sie müsste auch die frühere Cayley-Winkelbedingung verletzen.

Nach [`fixed_003_of_shape`](../MAATSO10/FixedShape.lean) genügt eine einzige homogene Polynomungleichung vom Grad zwölf

$$
31329 N^3 C^2 \le (100 N P+30 C^2)^2.
$$

Bei $N=1$ ist das genau $P+0.30C^2\ge1.77|C|$. Lean beweist die Implikation einschließlich der radialen Abschätzung. **Der universelle Beweis dieser Ungleichung fehlt.** Eine Verletzung der Ungleichung wäre zunächst nur ein Anlass, die Energie entlang der betreffenden Richtung zu minimieren.

## Reproduzierbarkeit und Herkunft

Christof Krieg übermittelte die geometrische Idee und den skalaren Transfer von Maatis Cloud als `MAAT_Sixth_165.zip`. Die Originaldatei `Bound.lean` wurde für sich geprüft. [`Sixth.lean`](../MAATSO10/Sixth.lean) übernimmt alle Beweise wortgleich. Nur die beiden Abfragen `#print axioms` stehen im [gemeinsamen Audit](../tools/Audit.lean). Die Geometrie, die Anbindung, die Tangente, die Kontrollen und der bedingte Satz zu 0.03 entstanden anschließend mit Codex.

| Eingabe | SHA-256 |
|---|---|
| MAAT_Sixth_165.zip | `ec644783a06069036d27aa87f3a6035cc7e4812893b4ab84ac8cffcfa44149f4` |
| Bound.lean | `d054b2cdff9d1c0cbdd8ca4005b473655439666d5b41286b0c9f445852c9dddb` |

Die [numerische Suche](../tools/search_sixth.py) benutzt je 1.440 Startpunkte aus neun Gruppen in allen 210 Koordinaten. Die vier Kontraktionen im Eigenrahmen liefern eine prüfbare Untergrenze für $r^2$. Beim Einsetzen dieser Untergrenze trat keine Verletzung auf. Der Kontrollfall $K=0.022$ ergab ungefähr $-0.01198721$. Weder die drei Energieziele noch die nachträglich untersuchte Winkelbedingung lieferten Werte unter $-10^{-9}$. Die ersten Optimierungen meldeten 7, 4, 5 und 78 erfolglose Beendigungen. Zusätzliche BFGS-Läufe nach kleinen Störungen dieser Endpunkte konvergierten gemäß Solver und fanden ebenfalls keinen Wert unter der Toleranz. Die vollständigen [Protokolle](../logs/six_search.txt) enthalten auch die fehlgeschlagenen Erstläufe als Anzahlen. Die Suche ist explorativ und liefert keine Lean-Prämissen.

Geprüfte Umgebung für die Suche war Python 3.11.8 mit NumPy 2.4.6 und SciPy 1.17.1. Die exakte Nachrechnung nutzt nur die Standardbibliothek. Die beiden Lean-Builds verwenden getrennte Ausgabeverzeichnisse mit gemeinsamem Lean 4.24.0 und Mathlib. Die drei erneut abgefragten Restfeldsätze sind bereits in den damaligen 392 Hauptabfragen enthalten.

~~~sh
sh tools/check.sh
. tools/env.sh
lake env lean tools/Residual.lean
python3 -B tools/check_six.py
python3 -B tools/search_sixth.py
~~~
