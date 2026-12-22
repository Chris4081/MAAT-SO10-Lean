import Overall
noncomputable section
namespace VZero
set_option maxHeartbeats 6500000

-- Positive and negative parts of the diagonal difference of the two inner tensors.
theorem inner_odd (b d P u pos neg : ℝ)
    (tr : pos-neg=b-d) (tv : (pos+neg)^2 ≤ (b+d)^2-4*P)
    (groups : u+(b-d)^2/4 ≤ pos^2+neg^2) :
    u ≤ 3/4*(b-d)^2+2*(b*d-P) := by
  linarith only [congrArg (fun x : ℝ => x^2) tr,tv,groups]

-- Variance cost of the exterior square of the four rows of F.
theorem outer_odd (x y p q v w t : ℝ)
    (hp : v^2 ≤ 3/2*(x^2-4*p^2)) (hq : w^2 ≤ 3/2*(y^2-4*q^2))
    (ht : t ≤ (v+w)^2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    t ≤ 3/2*((x+y)^2-4*(p^2+q^2)) := by
  have a : v*w ≤ 3/2*x*y := by
    by_contra! h
    have r := mul_le_mul (show v^2 ≤ 3/2*x^2 by linarith [sq_nonneg p])
      (show w^2 ≤ 3/2*y^2 by linarith [sq_nonneg q]) (sq_nonneg w)
      (by linarith [sq_nonneg x])
    have m : 0 ≤ 3/2*x*y := by exact mul_nonneg (mul_nonneg (by norm_num) hx) hy
    linarith only [r,mul_pos (sub_pos.mpr h) (show 0 < v*w+3/2*x*y by linarith only [m,h])]
  linarith only [hp,hq,ht,a]

-- Common quadratic support. A free tangent point w can even lie outside the box.
theorem tangent (x H K w b C : ℝ) (low : 0 ≤ x) (high : x ≤ H)
    (nn : 0 ≤ C) (maj : b-2*C*w ≤ K) (pos : 0 ≤ K) :
    b*x-C*x^2 ≤ C*w^2+K*H := by
  linarith only [mul_nonneg nn (sq_nonneg (x-w)),mul_le_mul_of_nonneg_right maj low,
    mul_le_mul_of_nonneg_left high pos]

theorem ellipsoid (X Y O r C P Q M b c x y H J u v : ℝ)
    (nn : 0 < C) (p : 0 ≤ P) (q : 0 ≤ Q)
    (h : O^2+P*X^2+Q*Y^2 ≤ M)
    (xx : 0 ≤ X) (xh : X ≤ H) (yy : 0 ≤ Y) (yj : Y ≤ J)
    (hx : b-2*(C*P)*x ≤ u) (hy : c-2*(C*Q)*y ≤ v)
    (pu : 0 ≤ u) (pv : 0 ≤ v) :
    b*X+c*Y+r*O ≤ C*(M+P*x^2+Q*y^2)+r^2/(4*C)+u*H+v*J := by
  have a := tangent X H u x b (C*P) xx xh (mul_nonneg nn.le p) hx pu
  have d := tangent Y J v y c (C*Q) yy yj (mul_nonneg nn.le q) hy pv
  have t : r*O ≤ C*O^2+r^2/(4*C) := by
    have hh : 0 < 4*C := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ hh]
    linarith only [sq_nonneg (r-2*C*O)]
  linarith only [a,d,t,mul_le_mul_of_nonneg_left h nn.le]

theorem slope (m y W D : ℝ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (block : W=m^2+y^2) (hw : 31/27 ≤ W)
    (d0 : 0 ≤ D) (d1 : D ≤ 23/75) (del : 2*y^2 ≤ (4/3+D)^2/4) :
    0 < m ∧ 0 ≤ y/m ∧ y/m ≤ 33/50 := by
  have cap := pow_le_pow_left₀ (show 0 ≤ 4/3+D by linarith) (show 4/3+D ≤ 4/3+23/75 by linarith) 2
  have p : 0 < m := by by_contra! h; rw [le_antisymm h hm] at block; linarith
  refine ⟨p,div_nonneg hy hm,(div_le_iff₀ p).mpr ?_⟩
  by_contra! bad
  linarith only [block,hw,cap,del,
    mul_pos (sub_pos.mpr bad) (show 0 < y+33/50*m by linarith)]

-- The angular lower bound is an endpoint check for a concave quadratic if
-- l^2 ≤ cap^2/(31/27). The two affine endpoint tests are evaluated separately.
theorem angular (m y l K i j : ℝ) (hm : 0 < m) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hw : 31/27 ≤ m^2+y^2)
    (lo : i ≤ y/m) (hi : y/m ≤ j) (ij : i < j)
    (conc : 31/27*l^2 ≤ K^2)
    (a : K^2*(1+i^2) ≤ 31/27*(1+l*i)^2)
    (b : K^2*(1+j^2) ≤ 31/27*(1+l*j)^2) : K ≤ m+l*y := by
  have u := sub_nonneg.mpr ((le_div_iff₀ hm).mp lo)
  have v := sub_nonneg.mpr ((div_le_iff₀ hm).mp hi)
  have mid : K^2*(m^2+y^2) ≤ 31/27*(m+l*y)^2 := by
    by_contra! bad
    linarith only [mul_pos (sub_pos.mpr ij) (sub_pos.mpr bad),
      mul_nonneg (mul_nonneg u v) (mul_nonneg (sub_pos.mpr ij).le (sub_nonneg.mpr conc)),
      mul_le_mul_of_nonneg_left a (mul_nonneg hm.le v),
      mul_le_mul_of_nonneg_left b (mul_nonneg hm.le u)]
  by_contra! bad
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg K),mid,
    mul_pos (sub_pos.mpr bad) (show 0 < K+(m+l*y) by linarith [mul_nonneg hl hy])]

-- The endpoints of the even and odd supports are checked by certificate.py.
-- The two inequalities allow a common positive margin eps.
def Supports (m y D : ℝ) : Prop :=
  ∃ a b c d e t r l K A s eps pe po : ℝ,
  0 ≤ a ∧ 0 ≤ t ∧ 0 ≤ r ∧ 0 < A ∧ 0 < eps ∧
  a+b+c+d+e=1 ∧ 4*a+3*b+2*c+d=8/3-D ∧
  K ≤ m+l*y ∧ A+s*(4/3+D) ≤ K+r*t ∧
  m+l*y+r*t ≤ pe+po ∧
  pe+eps*(c+e) ≤ A*a+(A+2*s)*c+(A+4*s)*e ∧
  po+eps*(b+d) ≤ (A+s)*b+(A+3*s)*d ∧ a < 1

theorem close_supports (m y D : ℝ) (input : Supports m y D) : False := by
  obtain ⟨a,b,c,d,e,t,r,l,K,A,s,eps,pe,po,_,_,_,_,ep,tot,deg,ang,sl,add,even,odd,ha⟩ := input
  linarith only [ang,sl,add,even,odd,mul_pos ep (sub_pos.mpr ha),congrArg (fun x : ℝ => A*x) tot,
    congrArg (fun x : ℝ => s*x) tot,congrArg (fun x : ℝ => s*x) deg,
    congrArg (fun x : ℝ => eps*x) tot]

#print axioms inner_odd
#print axioms outer_odd
#print axioms tangent
#print axioms ellipsoid
#print axioms slope
#print axioms angular
#print axioms close_supports
end VZero
