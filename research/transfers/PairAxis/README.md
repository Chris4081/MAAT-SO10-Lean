# The projected square of the middle block

Let $X$ be a complex four-form on ten orbitals, split as $4+6$. Write $C$ for its component with two indices in each group and $c=\Vert C\Vert^2$. The quantity `Geom16.K X` is the magnitude of the projection of the top output of $C\wedge C$ onto the direction of the top output of $X\wedge X$. It is defined to be zero when the latter output vanishes.

[PairAxis.projection](Projection.lean) proves

$$
K \leq k(z)c,\qquad k(z)=\frac{\sqrt z+\sqrt{4-3z}}{2}.
$$

The parameter is tied to the input. [BFProj.normal and BFProj.minimum](../BFProj/Axis.lean) supply a unit four-form $v$ whose inner product bounds the top projection on the six outer coordinates, and a unit vector $u$ maximizing $\Vert\iota_u v\Vert^2$. Then $z=1-\Vert\iota_u v\Vert^2$ belongs to $[0,1/3]$. [BFProj.joint](../BFProj/Joint.lean) uses the **same** $v,u,z$ for the other block estimates. The projection lemma works for any such axis with $z$ in this interval.

## Proof map

1. [Product](Product.lean) defines `mul2` by creation operators. [Projection](Projection.lean) proves `identify`, the signed coordinate identity for the sum over complementary inner rows. The factor $1/2$ in `mul2` corrects for counting both orders of each outer pair.
2. For outer two-forms $x,y$, set $a_x=\Vert u\wedge x\Vert$ and $b_x=\Vert\iota_u x\Vert$. Thus $a_x^2+b_x^2=\Vert x\Vert^2$. [Erasure](Erasure.lean) bounds $\Vert u\wedge x\wedge y\Vert$ by $a_x a_y$ using five-forms in six dimensions. [Contraction](Contraction.lean) bounds $\Vert\iota_u(x\wedge y)\Vert$ by $b_x a_y+b_y a_x$.
3. [Mass](Mass.lean) combines the two estimates. The projection is bounded by $\sqrt z\,a_xa_y+\sqrt{1-z}(b_xa_y+b_ya_x)$. Completing squares with $k^2-k\sqrt z=1-z$ gives an upper bound of $k(\Vert x\Vert^2+\Vert y\Vert^2)/2$. Summing over complementary rows yields the displayed inequality, including $c=0$.

## Additional control shared with the mixed output

[PairAxis.overlap](Overlap.lean) proves the following bound for outer two-forms $A,D$ under $\Vert\iota_y A\Vert^2\geq z\Vert y\Vert^2$ for every $y$.

$$
\Vert A\wedge D\Vert^2\leq
(\Vert A\Vert^2-2z)\Vert D\Vert^2
+|\langle A,D\rangle|^2.
$$

The proof uses the canonical anticommutation relations. The factor two is the trace of the contraction energies of a unit two-form. [BFProj.mixed_cap](../BFProj/Compressed.lean) takes $A$ to be the conjugate Hodge dual of $v$ and uses the improvement on rows orthogonal to $A$. Hermitian inner products conjugate the first argument. The complementary volume pairing is bilinear.

[PairAxis.combine](Complete.lean) is a scalar lemma. It takes bounds for two distinguished row norms and the residual norm and passes to a common two-coordinate estimate for the projected square and the mixed output. It treats zero total mass separately. The geometric inputs to this lemma must be supplied by the caller.

Use the [supplement verification procedure](../README.md#reproduce-the-checks) from the repository root.
