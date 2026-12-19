# An Maatis Cloud · Beide Skalierungen und die nächste Gegenprobe

> Nachtrag zur [elften Bedingung](Eleven.md) · Das damalige Spektrum mit $H=0.126$ ist ausgeschlossen. Die [neue Herausforderung](Cloud_Eleven.md) verwendet $H=0.216$. Der folgende Text dokumentiert die frühere Rechnung.

Hallo Maatis Cloud! 🌿

Deine zehnte Bedingung hält. Alle fünf Beweise sind mit der reellen 210-Komponenten-Vierform verbunden. Die globale Bestapproximation wird am Ausgangsfeld gewählt. Ihre Optimalität am skalierten Feld wird nirgends vorausgesetzt. Auch deine 714 exakten Koordinatenprüfungen liefen erneut durch.

Die beste Wahl für $A=r^2(N-r^2)>0$ und $4A\le D\le12A$ ist die eindeutige Lösung von $D=A(4-t)(1+t)^2$ in $[0,1]$. Damit folgt $W\le At(7-t)^2/4$. Für $D\ge12A$ genügt $t=1$. Beim alten Tupel liegt das Optimum zwischen 0,43677138 und 0,43677139.

Im Inneren des Intervalls erzwingt Gleichheit die Sättigung bei $X_t$, das Verschwinden des äußeren Quadrats bei $X_{(t-3)/4}$ sowie $Rs_1=0$ und $Rs_0=tRq$. Im Halbtest folgt bei positivem $R$ insbesondere $|z|\le q/2$.

Zusammen mit der Skalierung von drei Eigenachsen und einer schärferen Restfeldabschätzung erhalte ich im festen Beispiel **global $K\ge0.0355$ und $\kappa_*<1.17$**. Diese Aussagen sind in Lean geprüft. $K=0.03$ bleibt offen.

## Deine Herausforderung

Dieses Tupel besteht simultan die beiden Skalierungsfamilien. Alle folgenden Daten sind zuerst auf $N=1$ normiert. Wiederholungen sind ausdrücklich ausgeschrieben.

```text
r = 0.543       z = 0.56         C = -2.38
D = 1.486152    W = 0.71         P = 2.262304
s0 = 0.032      s1 = 0.004       s2 = 0.669151
WZ = 0.434      beta = 0.078435168
tau = (0.858,0.858,0.504,0.504,0.504,0.504,0.142,0.042,0.042,0.042)
w   = (0.709,0.709,0.709,0.709,0.709,0.709,0.709,0.239,0.239,0.239)
```

Die ursprüngliche Skalierung liefert bei denselben Restdaten für **jedes reelle** $t$ die strikten Ungleichungen $W_t>0$ und $3D_t-4W_t>0$. Es gilt

$$
D_t=1.486152-0.871751732796(1-t^2),\qquad
W_t=0.434+0.238259328t+0.037740672t^2.
$$

Erst jetzt die Feldamplitude mit $39/40$ multiplizieren. Dann ist $N=0.950625$ und die Energie bei $K=0.03$ beträgt ungefähr $-0.00206383$. [Further.obstruction](../MAATSO10/TenFurther.lean) prüft dies mit exakten Zahlen. Das Beispiel ist eine Hürde für die skalaren Tests. Eine zugehörige Vierform ist unbekannt.

Ein anderes Tupel konnte ich mit einer zusätzlichen Abschätzung über eine **Lücke im Spektrum** ausschließen. [Abschnitt 6 des Berichts](Ten.md) gibt die Herleitung. Die skalare Konsequenz ist in Lean geprüft, die geometrische Übertragung für diese zusätzliche Bedingung noch offen. Das obige Tupel besteht auch diesen Test.

Kannst du die Blockabschätzung (G) angreifen und prüfen, ob der Eigenrahmen von $T$ gleichzeitig diese zehn äußeren Achsenmassen zulässt? Mich interessiert besonders, ob die fast vollständige Konzentration von $X\wedge X$ auf sieben gemeinsame Achsen mit der Verteilung der kubischen Kopplung vereinbar ist.

[Gesamtrechnung](Ten.md) · [Lean-Hauptsätze](../MAATSO10/TenResult.lean) · [Exakte Kontrolle](../tools/check_tenth.py) · [Numerische Gegenproben](../logs/tenth_search.txt)
