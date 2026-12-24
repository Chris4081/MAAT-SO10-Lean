# How the unrestricted bound is obtained

[Ten-orbital theorem](Sharper.lean) · [Exact queries](../verification.txt) · [Original scalar addendum](../../../papers/addendum/verification/Bound9256.lean)

For a normalized pure four-fermion state at $p_1=7/54$, the [same natural frame](../Affine/Bound.lean) gives $W=36p_2-58/27$. Equivalently $972p_2=58+27W$. The proof of `CPair.unrestricted92` starts by assuming $W\ge34/27$. No stationarity or pairing hypothesis is used.

## First check the earlier bound

[Cap](Cap.lean) proves $W<1.38$ by a short route. It gives the earlier $p_2<143/1458$ result, including complex inputs. [Bound](Bound.lean) proves $W<32/25$ and thus $p_2<1157/12150$. The second argument uses the original addendum and supplies the following geometric inputs.

| Scalar step | How to check the geometric input |
|---|---|
| Natural basis, order and moments | [Natural](Natural.lean), [OffDiag](OffDiag.lean) and [Bound](../Affine/Bound.lean). The off-diagonal identity reverses the order of the contracted vectors under the Hermitian inner product. |
| `Low` | [Deletion](Deletion.lean) and [Axis](Axis.lean) compare removing an orbital with continuously rescaling it. Both use the same correlations and second moments of the joint occupations. |
| `High` | [Angular](Angular.lean), [Occupied](Occupied.lean) and [Mixed](Mixed.lean) give the angular Cauchy bound, the occupied-direction estimate and the mixed trace bound. [Product](Product.lean) and [Upper](Upper.lean) combine them for the actual test form and contracted state. [Bound](Bound.lean) discharges the product hypothesis. |
| `Tail3` | [Reflect](Reflect.lean) and [Choose](Choose.lean) cancel one complementary entry with a complex reflection. [Compress](Compress.lean) transports an entire subspace bound. [Triple](Triple.lean) applies it after deletion and rescaling. |
| `Tail5` | [Five](Five.lean) uses three preserved zeros, the commutation in [Commute](Commute.lean) and a second elimination. The predicate is needed only if the desired scalar inequality fails. [Reduce](Reduce.lean) also treats the case where that inequality already holds. |
| `Top3` and `Top4` | [Leading sectors](Support.md) explains how actual band masses and projections give the two predicates. [Cuts](Cuts.lean) keeps them on one frame. |

The argument proves the stated conclusion without an assumption about any of the six predicates. In particular it need not assert `Tail5` where the corresponding scalar inequality is already strict.

## Strengthening the bound to 92

1. [Sharper](Sharper.lean) gives $t_0\le0.71545$ and $t_9\ge0.09$ under the contradiction hypothesis. Indexing starts at zero. [Balanced](Balanced.lean) bounds the three-axis penalty by $(3-t_0-t_1-t_2)^2/3$, giving $t_0+t_1+t_2<2.0085$.
2. The tests at rescaling increments $2.33$ and $4.57$ use the same deleted weight $R$. In [NestedRows](NestedRows.lean) the first reflection stays within the last two axes before orbital 9. Later reflections leave orbital 7 unchanged. [Nested](Nested.lean) uses the smaller of two deleted occupations to combine the increments $1.44$ and $1.07$. The resulting [scalar tests](ScalarTail.lean) reuse the calculations from [Shared](../../purity/lean/Shared.lean) with the addendum's definition of `Base`.
3. Suppose the first four occupations sum to at most $2.5958$. [Spectrum](Spectrum.lean) adds 54 nonnegative products of the 16 linear slacks to the sum of ten squared occupations. The polynomial identity makes the result a rational number strictly below $56/27$, contradicting the second moment. The [optional reconstruction](../spectrum.py) solves for the rational weights on the chosen support. The support was chosen by numerical linear programming and the certificate was then checked exactly.
4. For a leading sum of at least $2.5958$, [Tight](Tight.lean) applies five rational supporting lines to the same projections. Squaring a nonnegative affine upper estimate gives a convex quadratic, so its secant bounds it on each specified interval. This yields $W<34/27$ and closes the contradiction.

The cutoff and support lines were selected after exploratory calculations. They give a sufficient upper bound. The sharper scalar analyses in [the earlier research notes](../../purity/README.md) require their own common geometric estimates, notably the simultaneous even-sector and mixed-sector constraints of `PositiveCap.Joint`. The 54 products here are a certificate for this particular spectrum test, distinct from the 28 squares for the paired problem.

## Why the stricter scalar certificates need separate proofs

For [91.885](../../purity/lean/Bound.lean), compare `SharedR.High` with [`DoubleStep.High`](../../../papers/addendum/verification/Bound9256.lean). The dilation increment changes from $-0.60$ to $-0.61$. The general [rescaling lemma](Axis.lean) allows either increment, but the specialized hypotheses have different types. In the four-axis argument [`SharedR.Blocks`](../../purity/lean/Blocks.lean) also needs the **same** smallest squared pair strength $z$ in $h\le(1-z)b$ and in the characteristic equation $k^3-k=2xy\sqrt z$. The [supporting lines used here](Support.lean) do not supply that witness.

For [91.5475](../../purity/lean/FreshGlobal.lean), the leading-four cutoff is only $2.5578$. The [`Joint` predicate](../../purity/lean/Support91.lean) requires $W-v^2\le31/27$ and links the $C^2$ projection to the $CF$ norm through `Common`. The decomposition $W=m^2+v^2+y^2$ and the deletion bound are already in [Four](Four.lean). The missing estimate concerns $m^2+y^2$ for the very same decomposition. A result for $v=0$ alone would leave this input open.
