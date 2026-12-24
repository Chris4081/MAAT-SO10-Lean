# Two-axis estimates for the occupation sum

This directory contains spectral inputs to the ten-orbital argument. Write $W=\|X\wedge X\|^2$. The ordered one-body occupations are $t_0\ge\cdots\ge t_9$, the eigenvalues of $4\gamma_1$. Put $L=t_0+t_1+t_2+t_3$. For a complex state of norm one at $p_1=7/54$, [the natural-frame lemma](../Affine/Bound.lean) gives $\sum_i t_i=4$, $\sum_i t_i^2=56/27$ and $972p_2=58+27W$.

| Lean declaration | Hypothesis on the same state | Necessary consequence |
|---|---|---|
| [`CPair.leading91885`](Threshold.lean) | $W\ge251/200$ | $L\ge2.5921$ |
| [`Range91.leading`](Leading.lean) | $W\ge497/400$ | $L\ge2.5578$ |
| [`Range91.strong`](Strong.lean) | $W\ge497/400$ | $L\ge2.5879$ |

The first result uses the dilation increment $-0.61$ and the spectrum identity in [SharedProducts](SharedProducts.lean). The second reuses the method of [FreshGlobal](../../purity/lean/FreshGlobal.lean) with actual contractions, the [nested row construction](Nested.lean), [tail inequalities](Cuts.lean) and [FreshProducts](FreshProducts.lean). The third sharpens the second. Each implication concerns a single diagonal, sorted frame. The final exclusion of such states also needs an upper bound on $W$ at large $L$.

## A test of the earlier spectral conditions

Consider the ordered vector

$$
v=(0.7206,0.7206,0.5788,0.545,0.459,0.247,
0.18225,0.18225,0.18225,0.18225).
$$

Set $t_i=2/5+\sqrt{1280000000/1282806207}(v_i-2/5)$. The trace and second moment are exact. These numbers meet the bounds on the first, last and first three occupations, as well as all three earlier linear tail tests at $497/400$. Yet $2.5578<L<2.5879$. This is a counterexample to deriving the larger cutoff from just those spectral conditions. It fails the new inequality $t_7+t_9>0.37398$. No claim is made that these numbers come from a four-form with the prescribed $W$.

## Keep both rows when rescaling

Let $N=\|X\|^2$. In [Coupled](Coupled.lean), take two distinct orbitals of occupations $m,n$ and joint occupation $p$. Assume the corresponding entry of the complementary skew matrix of $X\wedge X$ is zero. Let $R_i,R_j$ be the squared masses after deletion of the respective orbitals. With $d=N-m-n+p$ the two [row estimates](../Global/Eliminate.lean) give

$$
R_i\le 4(n-p)d,\qquad R_j\le 4(m-p)d.
$$

Multiply amplitudes containing $j$ by $\sqrt{1+h}$, $h\ge0$. The new squared norm is $N+hn$, the occupation of $i$ is $m+hp$, and the exterior weight is $(1+h)W-hR_j$. The zero entry ensures the whole row at $i$ has new squared mass $(1+h)R_i$. Applying the [incident bound](../Affine/Incident.lean) at $i$ now gives `Range91.common`,

$$
(1+h)W\le
4((1+h)(n-p)+h(m-p))d+
6(m+hp)(N-m+h(n-p)).
$$

This holds also for zero masses. A complex reflection in orbitals 7 and 8 gives the required zero while keeping $m=t_9$ and $n\le t_7$. Completing squares in $p$ and $m$ yields [four linear tests](Lines.lean) at $N=1$ and $W\ge497/400$.

| Dilation increment $h$ | Strict lower bound |
|---|---|
| 1.748 | $t_7+t_9>0.37398$ |
| 1.215 | $t_7+1.3t_9>0.42467$ |
| 0.721 | $t_7+1.9t_9>0.50402$ |
| 0.63 | $t_7+2.1t_9>0.52639$ |

## A second use after dilation

Set $j=t_9$, $t=t_7$, $f=t_5$. By trace, ordering, $L\ge2.5578$, $j\ge0.08$ and $j+t>0.37398$, one has $j\le0.241$, $t\le0.321$ and $f\le0.348$.

[JointRows](JointRows.lean) uses [nested reflections](../Global/NestedRows.lean) for three pairwise vanishing entries at indices 9, 7 and 5. The zero at 7,5 persists for every dilation at 9. Write $R$ for the weight after deleting orbital 9 and $x$ for the minimum of the two remaining occupations at 7 and 5 after that deletion. Then $R\le4x(1-j-x)$ and $W-R\le6j(1-j)$. For every dilation increment $a\ge0$, there exist $0\le r\le t$, $0\le u\le f$ giving the new occupations $(1+a)r-ax$ and $(1+a)u-ax$.

Let $F_h(N,m,n,p)$ denote the right side of the two-row inequality divided by $1+h$. Evaluate it with $N=1+aj$ and these new occupations. Its upper bound on $(1+a)W-aR$, combined with the two bounds on $R$, gives

$$
W\le\frac{F_h+4(a+b)x(1-j-x)+6bj(1-j)}{1+a+b}.
$$

[NestedLines](NestedLines.lean) completes squares in $p$ and $x$, then proves the resulting polynomial increases with $r,u$ in the required ranges. Two choices $(a,b,h)=(1.53,1.01,0.423)$ and $(3.6,2.5,0.4)$ give the two quadratic upper bounds `bound0 j t f` and `bound1 j t f`.

## Exact spectral certificates

Assume $L\le2.5879$. On each interval, the certificate adds positively weighted nonnegative terms to $\sum t_i^2$ and proves the result is a constant strictly below $56/27$. The terms are products of linear slacks and one or both quadratic bounds minus $497/400$. The endpoints are included in both adjacent proofs.

| Range of $j$ | Linear slack products | Quadratic terms | Margin above zero, rounded |
|---|---:|---:|---:|
| [0.08 to 0.123](Spectrum0.lean) | 53 | 1 | 0.00017563 |
| [0.123 to 0.162](Spectrum1.lean) | 52 | 2 | 0.00049956 |
| [0.162 to 0.241](Spectrum2.lean) | 53 | 1 | 0.00011409 |

Parameters and active terms were selected by exploratory numerical optimization. Lean checks the rational identities and positivity directly. The optional [reconstruction](reconstruct.py) uses SymPy to verify the scalar example, reconstruct the square completions and solve the 54 coefficient equations from the selected supports. From the repository root run

~~~sh
python3 -B research/transfers/Range91/reconstruct.py
~~~

For the Lean checks use the [supplement instructions](../README.md).
