# Closed mass test in arbitrary row coordinates

[General.lean](General.lean) imports the original canonical test and the Youla decomposition. [Fixed.lean](Fixed.lean) relates the result to the matrix convention of the Pfaffian paper.

For $n$ free unit-strength pairs with columns $u_i,v_i$ over the reals or complexes, prescribe

$$
W=\sum_i(u_i v_i^{\mathsf T}-v_i u_i^{\mathsf T}),\qquad
m=\sum_i(\|u_i\|^2+\|v_i\|^2).
$$

**PCT.MassTransfer.criterion** proves that such columns exist exactly when $W$ is skew-symmetric, its rank is at most $2n$, and $\mathrm{Re}\,\mathrm{tr}\sqrt{WW^*}\le m$. If the array has no entries, one must also require $m=0$. The theorem includes zero targets and odd row counts. **eliminate_gram** gives the same test for the existential positive-block condition.

The rectangular Youla frame pulls the alternating product back by transpose and the Gram matrix by adjoint. Pullback can discard mass orthogonal to the frame. The construction in the opposite direction preserves the required mass exactly. **cost_normal** identifies the trace norm as twice the sum of the active pair strengths of $W$, including multiplicities.

**fixed_target** handles the paper's normalization $Q=2(RAR^{\mathsf T}+YJY^{\mathsf T})$. It applies the test to $W=Q/2-RAR^{\mathsf T}$ with $m=M-\|R\|_F^2$. The fixed and free groups have no cross-pairing. Fixing half a pair or allowing unequal strengths in the free pairing $J$ requires a separate argument. This result imposes no assumptions on a four-fermion realization.
