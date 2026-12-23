# MAAT-SO10-Lean

**Drei mathematische Fragen in Lean 4** · Christof Krieg · 23. Dezember 2026 · [English](README.md)

| Forschungsfrage | Ergebnis und Beweisstand | Einstieg in Lean | Paper | Offene Frage |
|---|---|---|---|---|
| Bestimmen lokale Messungen den Grundzustand eines SO(10)-Potentials? | Zwei Beispiele stimmen bis zur dritten Ableitung überein. Unter den Voraussetzungen des Papers ist Grad sechs minimal. **Formal bewiesen.** | [MAAT.paper_v11](MAATSO10/Paper.lean) | [Same Hessian, Different Ground States](sources/Krieg_Same_Hessian_Different_Ground_States_v1.1_2026.pdf) | Bestimmt die Cayley-Richtung die globale Schwelle? |
| Wie rein kann ein Fermionenpaar bei $p_1=7/54$ sein? | Im Fünf-Paare-Modell ist das Maximum $89/972$. **Formales Zertifikat und analytische komplexe Interpretation.** | [FermionPurity](Fermion/FermionPurity.lean) · [Lesehilfe](Fermion/FreeL/README.de.md) | [Exaktes Paarmaximum](output/pdf/02_Pair_Maximum.pdf) | Kann eine allgemeine Vierform den Wert übertreffen? |
| Wie nahe können zwei Pfaffian-Niveaus liegen? | Exaktes Gradientenprofil und minimaler projektiver Abstand für feste reelle oder komplexe schiefe Paarungen. **Formal bewiesen, mit eigenen Randsätzen.** | [FullPf.full_profile](ProjectionCompatibility/Exact.lean) · [Nullniveau](ProjectionCompatibility/Zero.lean) | [Exact Gradient Profiles](output/pdf/05_Pfaffian_Profiles.pdf) | Welche Rahmen erreichen Gleichheit? |

## Projektionsverträglichkeit · 23. Dezember 2026

Wie weit muss sich eine normierte Matrix mindestens drehen, damit der Pfaffianbetrag einen zweiten vorgegebenen Wert erreicht? Ein einziger Kreisbogen liefert alle kürzesten Abstände. Bei mehr aktiven Spaltenpaaren als Zeilenpaaren scheitert eine feste lineare Reduktion auf eine quadratische Matrix derselben Zeilenzahl. Der [Dimensionssatz in Lean](ProjectionCompatibility/Obstruction.lean) beweist sogar, dass schon die Nullstellenentscheidung auf dem gesamten Matrizenraum mindestens Zeilenzahl mal Rang der Paarung an linearen Koordinaten benötigt.

[Eigenständige Bibliothek](ProjectionCompatibility/README.md) · [Deutscher Prüfbericht](papers/projection/AUDIT.de.md) · [Paper und Grafiken](papers/projection/README.md) · [Zuordnung zu Lean](papers/projection/CROSSWALK.md) · [Literaturvergleich](papers/projection/LITERATURE.md)

## Frühere Ergebnisse

* **22. Dezember** · [Fermionenrechnungen mit Beispielen](research/purity/README.de.md). Bei der angegebenen Reinheit bleibt $972p_2<91$ offen.
* **21. Dezember** · [Neun und zehn Orbitale](output/pdf/04_Nine_and_Ten.pdf) und [die vier Fermionenarbeiten](papers/README.md).
* **19. Dezember und früher** · [Forschungsverlauf, SO(10)-Voraussetzungen und Zitierhinweise](docs/Research-History.de.md). [Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25340168) archiviert die ursprüngliche Formalisierung. Für Erweiterungen die jeweilige Git-Version angeben.

## Eine Bibliothek prüfen

Lean und Mathlib sind auf v4.24.0 festgelegt. Die Matrixbibliothek lässt sich aus einem frischen Stand ohne die beiden Physikbibliotheken prüfen.

```sh
lake exe cache get
lake build ProjectionCompatibility
python3 -B verification/projection/check.py reports
```

Für größere Builds gibt es eine [speicherschonende Anleitung](REPRODUCIBILITY.md). Der [Workflow](.github/workflows/verify.yml) trennt drei Bibliotheksprüfungen und die numerischen Kontrollen. Standardziel bleibt `MAATSO10`. [Begutachtung](REVIEW.md) · [Beweisstand](VERIFICATION_STATUS.md) · [Offene Fragen](OPEN_PROBLEMS.md) · [KI-Einsatz](AI_TRANSPARENCY.md) · [Lizenzen](ATTRIBUTION.md)
