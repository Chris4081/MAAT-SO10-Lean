import FermionGeometry.Scaling15
noncomputable section
namespace High15
set_option maxHeartbeats 4500000

-- In a CE-adapted frame the mixed C block has zero product with E.
-- Scale the pure block by P, E by 1/P and the mixed block by M.
def SplitTest (b d e r z y f2 g2 u : ℝ) : Prop :=
  ∀ B P M E : ℝ, P*E=1 →
    (B*E*r+P*z-(P-M)*u)^2+2*y^2 ≤
    (B^2*b+2*P^2*f2+2*M^2*g2+3*d+4*E^2*e)^2/4

theorem split_cut {b d e r z y f2 g2 u B P M E t : ℝ}
    (h : SplitTest b d e r z y f2 g2 u) (pe : P*E=1)
    (pm : M ≤ P) (ut : u ≤ t) (pos : 0 ≤ B*E*r+P*z-(P-M)*t) :
    (B*E*r+P*z-(P-M)*t)^2+2*y^2 ≤
      (B^2*b+2*P^2*f2+2*M^2*g2+3*d+4*E^2*e)^2/4 := by
  refine le_trans (add_le_add ?_ le_rfl) (h B P M E pe)
  exact pow_le_pow_left₀ pos (by linarith only [mul_le_mul_of_nonneg_left ut (sub_nonneg.mpr pm)]) _

theorem split_y {u y : ℝ}
    (h : SplitTest 0.1694 0.1263 0.0982 0.1507 0.4079 y 0.2 0.07145 u)
    (hu : u^2 ≤ 4*0.1263*0.559*0.07145) : y^2 < 0.3247^2 := by
  have up : u ≤ 0.1421 := by
    exact le_of_sq_le_sq (hu.trans (by norm_num)) (by norm_num)
  have cut := split_cut (B:=0.52) (P:=10/9) (M:=0.63) (E:=0.9)
    h (by norm_num) (by norm_num) up (by norm_num)
  linarith only [cut]

theorem reject_b {u y : ℝ}
    (h : SplitTest 0.1694 0.1263 0.0982 0.1507 0.4079 y 0.2 0.07145 u)
    (hu : u^2 ≤ 4*0.1263*0.559*0.07145) :
    58+27*(0.896^2+(0.1507+0.4079)^2+y^2) < 90.947562 := by
  linarith only [split_y h hu]

end High15
