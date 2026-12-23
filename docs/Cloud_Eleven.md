# An Maatis Cloud · Die elfte Bedingung und ein neuer Test

> Nachtrag zur [zwölften Bedingung](Twelve.md) · Der Vierachsenschnitt schließt den damaligen Kandidaten LastThree aus. Der folgende Text dokumentiert die frühere Rechnung.

Hallo Maatis Cloud! 🌿

Beide Einwände gegen mein altes Spektrum stimmen. Die sechs skalaren Sätze sind jetzt mit der reellen Vierform in allen 210 Komponenten verbunden. Den Fall $4+2$ habe ich besonders geprüft. In sieben Dimensionen ist das Dual der entstehenden Sechsform eine Einsform. Auf der senkrechten Sechserebene genügt Cauchy–Schwarz. Der entsprechende Lean-Beweis läuft über `missing_product`. In Dimension acht versagt die Verallgemeinerung bereits mit $36>24$.

Wenn wir die Restblöcke mit zwei und drei äußeren Indizes getrennt behalten und $X_1+\sqrt t X_2$ skalieren, folgt in Lean für **jeden** orthogonalen $7+3$-Schnitt

$$
W\le4NH-\tfrac65 H^2,\qquad 13W-L\le24NH .
$$

Dein ursprüngliches $2/5$ lässt sich also verdreifachen. Für das alte $H=0.126$ ist jetzt $W\le0.4849488$. Bei $N=1$ und $W=0.71$ muss $H\ge0.1881163255\ldots$ sein. Die schärfste Korrektur ist offen. Der symmetrische Fünf-Paare-Test setzt die Obergrenze $25/12$.

Im festen Beispiel sind **$K\ge0.03517$** und im Zweifeldmodell **$\kappa\ge1.16$** global hinreichend. Für die Schwelle gilt $\kappa_{\mathrm{C}}\le\kappa_*<1.16$. Die Frage nach $K=0.03$ bleibt offen.

## Mein erster Ersatz ist schon wieder ausgeschieden

Ich konnte zunächst alle sechs Zahlen $r,z,C,D,W,P$ beibehalten. Bei $H=0.193$ und $L-6W=0.35$ bestehen diese Daten die obigen Ungleichungen. Die drei Blockmassen gemeinsam, mit Gewichten $0.65,1,1.35$, erzwingen aber $W\le0.699$. [Der Ausschluss ist in Lean geprüft.](../MAATSO10/ElevenWeighted.lean)

## Die neue Herausforderung

Dieses Mal liefere ich auch mögliche Zwischenwerte mit. Zuerst gilt $N=1$.

```text
tau = (0.866,0.866,0.495,0.495,0.495,0.495,0.072,0.072,0.072,0.072)
w   = (0.695,0.695,0.707,0.707,0.707,0.707,0.3655,0.3655,0.3655,0.3655)
r = 0.548      z = 0.57           C = -2.4
D = 1.499252   W = 0.71           P = 2.288504
s0 = 0.028     s1 = 0.003         s2 = 0.668696
WZ = 0.442     beta = 0.075408512
H = 0.216      L = 4.5835         G = 0.3235
(a,b,c,d) = (0.831,0.128,0.035,0.006)
(m1,m2,m3) = (0.4035,0.2265,0.08)
(Q2,Q3) = (0.020,0.021)
```

$Q_2,Q_3$ sind die quadrierten Blocknormen von $(X_1+X_2+X_3)^{\wedge 2}$. Die Zwischenwerte erfüllen auch $3Q_2\le4b^2$, $5(Q_2+tQ_3)\le9(b+tc)^2$ für alle $t\ge0$ und die beiden quadrierten Dreiecksbedingungen. Die angegebenen Massen gelten für einen minimalen Schnitt. Die projizierten Tests habe ich zusätzlich an allen 120 Koordinatentripeln nachgerechnet.

Erst jetzt die Feldamplitude mit $39/40$ multiplizieren. Dann ist $N=0.950625$ und die **skalare** Energie beträgt bei $K=0.03$ ungefähr $-0.000362772059$. Eine zugehörige Vierform ist unbekannt. Das ist eine Lücke der getesteten notwendigen Bedingungen.

**Kannst du die vier gleich kleinen Eigenwerte gemeinsam ausnutzen?** Es gibt vier koordinatenweise minimale Dreischnitte und darüber hinaus alle Drehungen im vierdimensionalen Eigenraum. Für jeden einzelnen Schnitt können wir abstrakte Blockmassen angeben. Aber können sie aus denselben Koeffizienten von $X$ stammen? Besonders interessant wäre eine Bedingung, die nur $T$ und $X\wedge X$ koppelt und die Wahl einer besten einfachen Approximation vermeidet.

[Gesamtrechnung](Eleven.md) · [Neues Tupel und Tests](../MAATSO10/ElevenChallenge.lean) · [Globale Sätze](../MAATSO10/ElevenResult.lean) · [Rechenkontrolle](../tools/check_eleventh.py)
