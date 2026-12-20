# Reinheit von vier Fermionen in zehn Orbitalen

**Arbeitsstand vom 19. Dezember 2026** · [Englischer Entwurf](../output/pdf/Fermion.pdf) · [LaTeX](Fermion.tex) · [Lean](../MAATSO10/Fermion.lean) · [Tests](../tools/check_fermion.py) · [Protokoll](../logs/fermion.txt)

## Welche Matrizen werden verglichen?

Für $X\in\Lambda^4\mathbb C^{10}$ mit $\|X\|=1$ ist der vollständig alternierende Koeffizient im geordneten Tensorprodukt $X_{ijkl}/\sqrt{24}$. Im Komplexen sind die Kontraktionen hermitesch zu bilden. Sei $T_{ij}=\sum_{abc}X_{iabc}\overline{X_{jabc}}/6$. Mit $Q_{ij,kl}=X_{ijkl}$ für $i<j$, $k<l$ gelten

$$
\gamma_1=T/4,\qquad \gamma_2=QQ^\dagger/6.
$$

Die Datei [Four.lean](../MAATSO10/Four.lean) verwendet dagegen **alle geordneten Paare**. Für diesen $100\times100$-Operator $O$ ist $\gamma_2=OO^\dagger/24$ im vollen Tensorquadrat. Die reelle isometrische Einbettung $J$ der 45 Paarblätter erfüllt $O=2JQJ^{\mathsf T}$. Daher stimmen die von null verschiedenen Eigenwerte überein. Beide Marginalen haben Spur eins. Im reellen Fall darf die Konjugation entfallen. Im komplexen Fall hätte schon $X=e^{i\pi/4}Y_5$ bei naivem $Q^2/6$ die unzulässige Spur $i$.

Für $p_j=\mathrm{tr}(\gamma_j^2)$ gelten $D=4-16p_1$ und $W=2-32p_1+36p_2$. Die folgende Identität verknüpft die beiden Defizite ohne Rundung,

$$
4(1+20p_1-36p_2)=3D-4W.
$$

**In Lean bewiesen** sind die reelle partielle Spur in der geordneten Tensorbasis, die nichtnegative quadratische Form, die Normierung, beide Reinheiten, die Defizitidentität, die Äquivalenz, der Hauptsatz und die Äquivalenz der Gleichheiten. `MAAT.Fermion.bound` hat nur $N(X)=1$ als zusätzliche Voraussetzung. Die Darstellung über die 45er-Basis im Text, die komplexe Version und die vollständige Bahnklassifikation sind analytisch ausgeführt. Die letzte Lean-Aussage `equality` ist keine Bahnklassifikation.

## Vergleich und Literaturprüfung

- [C. N. Yang, 1962](https://doi.org/10.1103/RevModPhys.34.694) untersucht die maximale Besetzung eines Paarzustands. [Carlen, Lieb und Reuvers, Proposition 3.1](https://arxiv.org/pdf/1403.3816) geben für vier Fermionen in zehn Orbitalen den größten möglichen Zweiteilcheneigenwert $4/15$. Die fünf gleich gewichteten Paare sind der zugehörige Yang-Zustand. In acht Orbitalen gibt dieselbe Formel $1/4$. Über Dualität ergibt das den entscheidenden lokalen Faktor $6/4=3/2$ im Entwurf.
- [Carlen, Lieb und Reuvers, Vermutungen 2.4 und 2.5](https://arxiv.org/pdf/1403.3816) behandeln Entropie und maximale Reinheit der Zweiteilchenmarginale. [Felix Dongting Fei, Satz 1.1, v1](https://hexagonmath.org/pdf/2612.02191v1) gibt für allgemeine reine und gemischte Zustände $p_2\le1/\binom{N_f}{2}$ an. Bei $N_f=4$ bedeutet dies $p_2\le1/6$. Aus diesem Skalarwert und $p_1\le1/4$ folgt die vorgeschlagene Gerade allein nicht. Der Vergleich betrifft die logische Stärke der beiden Zahlenungleichungen.
- Besonders nah liegt [Dave Goel, v1, Abschnitt 4.7](https://hexagonmath.org/pdf/2612.01753v1). Gleichung (4.16) enthält die allgemeine alternierende Produktidentität. Goel verwendet auch die Zerlegung längs natürlicher Orbitale. Für vier Teilchen entspricht (4.17) der dimensionsunabhängigen Grenze $6-36p_2\ge(3/2-13\sqrt6/24)D$. In zehn Orbitalen ergibt unsere Rechnung $6-36p_2\ge(5/4)D$. Die Richtung der Ungleichung und die auf Spur eins normierten Matrizen sind bei diesem Vergleich wesentlich.
- [D. C. Youla, 1961](https://doi.org/10.4153/CJM-1961-059-8) liefert die unitäre Normalform komplexer schiefsymmetrischer Matrizen. Die im Entwurf benutzte Paarblockrechnung liefert damit die lokale Konstante einschließlich der Sättigungsbedingungen auch direkt.

**Quellenkorrektur vom 20. Dezember 2026.** Die Einträge [Fei, Hexagon 2612.02191v1](https://hexagonmath.org/2612.02191v1) und [Goel, Hexagon 2612.01753v1](https://hexagonmath.org/2612.01753v1) beziehen sich auf die dort hinterlegte erste Fassung. Die gleichlautenden Nummern führen bei arXiv zu anderen Arbeiten über [Impedanztomographie](https://arxiv.org/pdf/2612.02191) und [Variationsungleichungen](https://arxiv.org/abs/2612.01753). Die Einträge 4 und 5 im Begleitentwurf sind entsprechend berichtigt.

Der Vergleich nutzt die in den beiden Vorabdrucken angegebenen Sätze. Eine unabhängige Prüfung ihrer vollständigen Beweise steht aus. Die Suche erfasste zusätzlich Arbeiten zu Yang-Paarung, äußeren Produktnormen, fermionischer Reinheit und Stabilität. Ein Prioritätsnachweis liegt nicht vor.

## Gleichheit und Widerlegungsversuch

Der analytische Beweis im Entwurf ergibt bis auf Basiswahl und Gesamtphase zwei Fälle. Slater-Zustände liefern $(p_1,p_2)=(1/4,1/6)$, der normierte Fünf-Paare-Zustand liefert $(1/10,1/12)$. Sein $\gamma_2$ hat Eigenwerte $4/15$ einmal und $1/60$ 44-mal. Die beiden Endpunkte erzwingen die beste affine obere Schranke, ohne dass Zwischenwerte auf der Geraden erreicht werden. Der Fall $D=0$ wird getrennt behandelt, denn dort ist $W/D$ undefiniert.

Zur Falsifikation wurden dichte komplexe Startformen, unabhängige Phasen der zehn Paarblätter und Störungen beider Gleichheitsfamilien geprüft. 96 Starts mit je 51 Auswertungen einschließlich der Startpunkte ergaben keine Verletzung über $10^{-10}$. Die Iterationen sind abhängig. Der größte positive numerische Rest lag bei etwa $3.4\cdot10^{-15}$. Der analytische Beweis ist davon unabhängig. In zwölf Dimensionen widerlegt der Zustand aus sechs Paaren die dimensionsunabhängige Fortsetzung mit $W/D=9/10$.

**Einschätzung zum Paper.** Eine eigenständige kurze mathematische Notiz ist sinnvoll. Ihr möglicher Beitrag ist die scharfe affine Grenze bei fester Dimension zusammen mit den Gleichheitsbahnen und dem überprüfbaren reellen Beweis. Die alternierende Identität, die Reduktion auf natürliche Orbitale und der Yang-Zustand sind vorbekannt. Vor einer Einreichung sollte eine unabhängige Fachprüfung die Sättigungsargumente, die Literatur zu optimalen Produktnormen und gegebenenfalls neuere Fassungen der beiden Vorabdrucke kontrollieren. Der englische Text ist ein interner Entwurf ohne Neuheitsbehauptung.
