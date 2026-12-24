# Three and four leading orbitals

These proofs supply the sector estimates in [Paper IV](../../../papers/addendum/source/Addendum.tex) to the scalar interface [Sectors.lean](../../../papers/addendum/verification/Sectors.lean). Indices begin at 0. For a normalized complex four-form, $t_i$ is the squared norm of the contraction along axis $i$, and $W$ is the squared norm of the exterior square. The coordinates of the latter use a skew matrix with a factor $1/2$ in its squared norm. The two cuts work in any fixed coordinate frame. Sorting is needed only for the final spectral argument.

## The cut after axis 2

[ThreeCut.top3](Three.lean) splits the actual state into bands with $3,2,1,0$ occupied inner axes. A test two-form on the seven remaining axes preserves that count under creation and annihilation. In the complementary pairing, only bands with counts adding to three survive. For a test with squared norm one the squared creation estimates are $1$ times the band mass for count three and $4/3$ times the mass for count one. The second constant follows from the annihilation energy and the sum of three residual squares in `ThreeCut.one`.

With band masses $a,b,c,e$ this yields

$$
W\leq \left(2\sqrt{ae}+2\sqrt{4bc/3}\right)^2+\sum_{i=0}^2(1-t_i)^2.
$$

The last sum pays for the entries of the skew matrix omitted by the test. The proof includes a test of zero norm.

## The cut after axis 3

[FourCut.four](Four.lean) proves the exact mass and occupation identities for the five sectors. It obtains $W=m^2+v^2+y^2$ and, for $L=t_0+t_1+t_2+t_3$,

$$
v^2+2y^2\leq (4-L)^2/4,\qquad
6(v^2+2m^2)\leq(2+L)^2,\qquad
12m^2\leq(6-L)^2.
$$

[AxisBalance.deletion_all](Balance.lean) extends deletion to any number of selected axes. It minimizes the sum of squared diagonal values on a compact set of frames preserving two traces. A plane rotation lowers the minimum if two entries differ. Applied to the six outer coordinates of the middle band, this bounds the squared projected term by $4c^2/3$, where $c$ is its mass. [FourCut.top4](Support.lean) combines that bound with the joint projection estimates in `Geom16.transfer`. All three numerical supporting lines concern the **same** $m,v$.

## What follows

[Cuts.lean](Cuts.lean) imports both proofs. For $p_1=7/54$, `CPair.natural_cuts` chooses a single natural frame for the 210 complex amplitudes with $W=36p_2-58/27$. Within this module, either of the following suffices for $W<32/25$, equivalently $p_2<1157/12150$.

* The largest occupation is at most $0.7051$ and the leading four occupations sum to at least $2.586$.
* The predicates `High`, `Tail3` and `Tail5` of [Bound9256.lean](../../../papers/addendum/verification/Bound9256.lean) and [Cascade.lean](../../../papers/addendum/verification/Cascade.lean) hold on that frame. [Axis.lean](Axis.lean) supplies `Low`.

These are sufficient conditions at the level of `Global.Cuts`. [Bound.lean](Bound.lean) discharges the remaining conditions for the unrestricted $1157/12150$ bound. [Sharper.lean](Sharper.lean) goes further and proves $972p_2<92$. The [proof guide](Proof.md) explains how the remaining geometric steps fit together.
