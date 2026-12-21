# Optional scalar checks

These are two additional consequences of the methods used in the note. Neither is required to prove Theorem 2. They explain the inputs of the accompanying Lean files. Operators, occupations and norms have the conventions on pp. 2 and 4.

## Joint defect in a deletion

In Eq. (3) write $\alpha=(r-1)ab-\mathrm{tr}(T_A T_B)$ and $\beta=ab-O$. When $ab>0$,

$$2(\alpha+\beta)\ge (b/a)\Delta_A+(a/b)\Delta_B+c\beta^2/(ab).$$

One may take $c=1/2$ generally, $5/8$ when the complement has dimension nine, and $10/9$ in the latter case for a natural axis. The unscaled identity handles $ab=0$.

Indeed set $U=T_A/a,\ V=T_B/b,\ z=O/(ab)$ and $\rho=\mathrm{tr}((U-V)^2)$. Expanding gives $2\alpha/(ab)=\Delta_A/a^2+\Delta_B/b^2-1+\rho$. For a maximizing direction of $O$, write $x,y$ for the Rayleigh quotients of $U,V$. The contraction of $A$ omits this direction, so $z\le x(1-y)$. With $E=x(1-y)-z$,

$$\rho+1-2z\ge(1-x)^2+y^2+2E,\qquad
(1-z)^2\le(1-x+y)^2+2E.$$

For the second inequality use $1-z\le1-x+y+E$ and $0\le 1-z\le1$. In nine dimensions the first inequality gains $(1-x+y)^2/8$ by the trace on the complementary eight axes. For a natural axis, $z=0$ and $\rho\ge1/9$. The scalar steps are in `Coupling.lean`.

## Stationary states at the lower witness level or higher

Use the real first variation of $W+mS-\lambda N$ at $N=1,\ S=56/27,\ W\ge31/27$. The multiplier convention matters. With this choice the scalar tests yield $m>0.6385$. No assumption of stationarity enters the upper bound in the PDF.

Let $p_I=|x_I|^2,\ s_I=\sum_{i\in I}t_i$ in a natural basis and $V=\sum_I p_I(s_I-S)^2$. Since $W>0$, two active determinants are disjoint. They cannot both have sum $S>2$, so $V>0$. The variation $(s_I-S)x_I$ has $dN=0,\ dS=4V$. A coefficient of $X^2$ missing $i,j$ has first variation equal to itself times $4-t_i-t_j-2S$. Thus

$$m=\frac{(2S-4)W+\sum_i t_iR_i}{2V}>0,\qquad
R_i=(1-2t_i)W+2m C_i,\qquad C_i=c_i-St_i.$$

The second formula follows by scaling one axis as in (7), with $\lambda=2(W+mS)$ by homogeneity. Since $c_i=\sum_{I\ni i} p_I s_I$, we have $C_i\le(L_4-S)t_i$. Write $a=t_1,j=t_{10}$. By Cauchy, $L_4^2/4+(4-L_4)^2/6\le S$, hence $L_4\le8/3$. Summing $(a-t_i)(t_i-j)\ge0$ gives $S\le4(a+j)-10aj$.

In `Station.lean`, `three_fifths` excludes $0\le m\le3/5$ by splitting at $1/4,3/8,1/2$. It uses (6), (8) at $H=0,-0.2$, the two extreme stationary equations, and $L_4\le4-6j$. `Multiplier.lean` then tests $3/5<m\le M=1277/2000$. Equation (8) at $H=-0.277$ and deletion force $j>0.2224$. If $a\le0.675$, the vector with entries $0.675$ three times, $0.6406$ once and $0.2224$ six times majorizes the spectrum, but its squared sum is smaller than $S$ by $10151/168750000$. Thus $a>0.675$ and $C_1\ge0$. At the top axis (6) and (8) with $H=1.277$, together with $6G^2\le4a^2-P$, contradict $2aW\le2M C_1+4(1-a)(a+G)$. The final conditional implication is `DoubleStep.stationary`. The variation and the operator-to-scalar translation above are analytic.
