# Two estimates from one complex four-form

Both [packet](Packet.lean) and [coupled](Coupled.lean) start with a normalized complex state of grade four in ten orbitals. Fix the first four orbitals as the inner space. Denote the blocks with $0,1,2,3,4$ outer indices by $A,B,C,F,E$ and their squared norms by $a,b,c,d,e$. The total inner occupation is $L=4a+3b+2c+d$. In the [four-axis decomposition](../Global/Four.lean) of $X\wedge X$, $m$ and $v$ are the norms of the outputs with four and three inner indices respectively. The two results are necessary estimates. A scalar solution need not come from a four-form.

## The common top direction

[Axis](Axis.lean) obtains a unit outer four-form $w$ by normalizing the adjoint image of the top output. If this image vanishes, use any unit determinant. On the compact unit sphere choose $u$ minimizing $\Vert u\wedge w\Vert^2=z$. The trace gives $0\leq z\leq 1/3$. For the four rows $B_i$ define

$$
h=\sum_i\Vert\iota_{B_i}w\Vert^2\leq (1-z)b.
$$

Replacing $z$ by the arithmetic mean $1/3$ in the pointwise contraction estimate would fail. For $w=e_{0123}$ and $u=e_0$ the squared contraction norm is one, as checked by `BFProj.zero_axis`.

[Cost](Cost.lean) and [Joint](Joint.lean) split $e=U+R$ into the squared norm along $w$ and the orthogonal remainder. With $K$ the projected contribution from $C\wedge C$ they give

$$
m\leq P+Q+K,\qquad v\leq X_1+Y_1+Z_1,
$$

$$
P^2\leq4aU,\qquad Q^2\leq4dh,\qquad
X_1^2\leq4(b-h)U,\qquad Y_1^2\leq4bR.
$$

The same $h$ limits the $BF$ and $BE$ contributions in opposite directions. The [first estimate](Blocks.lean) keeps $h\leq(1-z)b$ and uses $Z_1^2\leq6cd$ along with [the projected-square bound](../PairAxis/README.md) $K\leq k(z)c$, where $k(z)=(\sqrt z+\sqrt{4-3z})/2$.

## Keeping the mixed rows

The [second estimate](Common.lean) relaxes the cap on $h$ to $h\leq b$ but couples $K$ and $Z_1$. Here is how the shared coordinates arise.

1. [Kernel](Kernel.lean) and [Volume](Volume.lean) express the complex projection as a bilinear complementary pairing with the conjugate Hodge dual $D$ of $w$. The signed volume formula fixes the factors of two.
2. [Compressed](Compressed.lean) chooses one unitary inner basis that brings the scalar skew form $\langle D,C_{ij}\rangle$ into two pairs, $01$ and $23$. The four other rows are orthogonal to $D$. For these rows the overlap term in [PairAxis.overlap](../PairAxis/Overlap.lean) vanishes. Write $\alpha,\beta$ for the norms of the two distinguished rows of $C$ and $r$ for the combined norm of the others. Then $\alpha^2+\beta^2+r^2=c$ and

$$
K\leq2k(z)\alpha\beta+\sqrt{1-2z}\,r^2.
$$

3. [Mixed](Mixed.lean) uses that same basis for the product of the mixed output probe with a normalized $F$ block. Its corresponding row norms $i,j,s$ satisfy $i+j\leq1$ and $i^2+j^2+s^2\leq3/2$. Complementary rows give

$$
Z_1^2\leq 4d(\alpha j+\beta i+rs)^2.
$$

4. [PairAxis.combine](../PairAxis/Complete.lean) separates the sum of each distinguished pair from its orthogonal complement. This yields the common parameters for $K\leq qc$ and $Z_1^2\leq4cdg^2$ used in [the weighted estimate](../Joint/Dual.lean). Zero masses are included.

Neither geometric estimate requires a diagonal one-particle marginal or a prescribed purity. The global argument adds these conditions separately. See the [supplement verification procedure](../README.md#reproduce-the-checks).
