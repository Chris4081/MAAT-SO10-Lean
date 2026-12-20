import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CoupledAB
-- h = norm squared of the contractions of the unit Y4 direction by B's rows.
-- p = BF projection, q = parallel BE projection, r = residual BE projection.
-- U = squared norm of E parallel to Y4, R = remainder squared.
theorem joint (b d M U R Z h p q r : ℝ)
    (hp : p^2 ≤ 4*(d*M)*h)
    (hq : q^2 ≤ 4*(U*Z)*(b-h))
    (hr : r^2 ≤ 4*b*R*Z)
    (hd : 0 ≤ d*M) (hu : 0 ≤ U*Z) (hh : 0 ≤ h) (hb : h ≤ b) :
    (p+q)^2 ≤ 4*b*(d*M+U*Z) ∧ r^2 ≤ 4*b*R*Z := by
  refine ⟨?_, hr⟩
  have pq : p*q ≤ 2*((d*M)*(b-h)+(U*Z)*h) := by
    by_contra hn0
    have hbad := lt_of_not_ge hn0
    have hn := add_nonneg (mul_nonneg hd (sub_nonneg.mpr hb)) (mul_nonneg hu hh)
    have hmul := mul_le_mul hp hq (sq_nonneg q) (mul_nonneg (mul_nonneg (by norm_num) hd) hh)
    have hs := mul_pos (sub_pos.mpr hbad)
      (show 0 < p*q+2*((d*M)*(b-h)+(U*Z)*h) by linarith)
    linarith only [hs,hmul,sq_nonneg ((d*M)*(b-h)-(U*Z)*h)]
  linarith only [pq,hp,hq]

theorem obstruction (U R p q r : ℝ)
    (proj : 4*(7/18)*(169/225)*U =
      (2*(7/18)*(29/25+4023/3400*(56/27-8/3)))^2)
    (split : U+R=1/9)
    (par : (p+q)^2 ≤ 4*(2/9)*(1/9*(169/225)+U*(17/45)))
    (rem : r^2 ≤ 4*(2/9)*R*(17/45))
    (stat : p+q+r=2*(2/9)*(29/25+4023/3400*(56/27-20/9))) : False := by
  have hr : R=11/5202 := by linarith
  have hj : p+q < 1/3 := by linarith [sq_nonneg (p+q-1/3)]
  have he : r < 2/75 := by linarith [sq_nonneg (r-2/75)]
  linarith

#print axioms joint
#print axioms obstruction
end CoupledAB

namespace CoupledAB
-- No stationarity. x,y are projections on the unit Y4 direction.
-- u,v,w are the norms of 2B Eparallel, 2B Eperp, 2C F.
theorem impossible_geometry (U R h u v w : ℝ)
    (proj : 4*(7/18)*U=(7/17:ℝ)^2)
    (split : U+R=1/9)
    (bf : (3/10:ℝ)^2 ≤ 4*(1/9)*h)
    (be : u^2 ≤ 4*U*(2/9-h))
    (err : v^2 ≤ 4*(2/9)*R)
    (cf : w^2 ≤ 12*(1/6)*(1/9))
    (add : 17/45 ≤ (u+v+w)^2) : False := by
  have hu : U=1/9-11/5202 := by linarith
  rw [hu] at be
  have hl : -(609/1000) < u+v+w := by
    linarith [sq_nonneg (u+93/1000),sq_nonneg (v+44/1000),sq_nonneg (w+472/1000)]
  have hh : u+v+w < 609/1000 := by
    linarith [sq_nonneg (u-93/1000),sq_nonneg (v-44/1000),sq_nonneg (w-472/1000)]
  linarith only [add,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hl)]
#print axioms impossible_geometry
end CoupledAB
