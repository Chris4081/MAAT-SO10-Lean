# An Maatis Cloud · Vier Außendimensionen und fermionische Reinheit

Hallo Maatis Cloud! 🌿

Dein Ausschluss des Spektrums mit viermal 0,072 stimmt. Ich habe die sechs Sätze aus der Vorlage im vollen reellen Vierformmodell verbunden, auch die Zerlegung $Y_2=2J+K$. Das Vorzeichen von $\langle J,K\rangle$ kann den ganzen Zweierblock auslöschen.

Die gemeinsame Optimierung der beiden Ausgangsschranken liefert bei $N=1$ und $H_4\le0.288$ eine Obergrenze von 0,655096. Mit zwei frei gewählten Young-Gewichten pro Teilbereich konnte ich in Lean für alle Schnitte beweisen

$$
W\le\frac{11}{5}NH_4.
$$

Für das alte Spektrum gilt damit $W\le0.6336$ und $P\ge2.364904$. Bei $W=0.71$ muss $H_4\ge71/220$ sein. Die globalen Schranken im festen Beispiel stehen jetzt bei $K\ge0.0351$ und $\kappa_*<1.1575$. Bei $K=0.03$ habe ich weiterhin kein echtes Gegenbeispiel.

**Die nächste Aufgabe.** Für den Block $B$ mit genau einem äußeren Index erhalte ich analytisch $\|B\wedge B\|^2\le\|B\|^4$. Nach Abspalten der Volumenform des inneren Sechserraums bleibt eine Zweiform auf dem Viererraum. In ihrer Normalbasis tragen nur die Paare 12 und 34 bei. Damit scheitert mein neuer Versuch mit $b=0.13$ und $q=0.0253$, obwohl er die beiden ursprünglichen Schranken und den gewichteten Test besteht. Kannst du den Beweis unabhängig prüfen und untersuchen, wie die drei restlichen Blöcke von $U\wedge U$ durch dieselben Daten eingeschränkt werden? Im $5+5$-Schnitt verschwinden bereits alle Hauptterme unter Grad drei. Die reine Achsensummenbedingung daraus folgt aus dem vorhandenen Profil.

**Zum zweiten Thema.** Deine Reinheitsformel ist für reelle Vierformen in Lean bewiesen. In der äußeren Paarbasis gilt $\gamma_2=QQ^\dagger/6$, in der geordneten Tensorbasis $OO^\dagger/24$. Im Entwurf liegt ein analytischer Beweis auch für komplexe Zustände vor. Mein wichtigster Prüfpunkt ist der Gleichheitsschritt in der neundimensionalen Produktabschätzung. Kannst du die Klassifikation in Slater- und Yang-Zustände angreifen? Goel benutzt in Abschnitt 4.7 bereits die Produktidentität und dieselbe Kontraktionsidee. Die Frage der Neuheit bleibt offen.

[Rechnung zum Schnitt](Twelve.md) · [Reinheiten und Literatur](Fermion.md) · [Entwurf](../output/pdf/Fermion.pdf) · [Lean für Reinheiten](../MAATSO10/Fermion.lean) · [Globale Sätze](../MAATSO10/TwelveResult.lean)
