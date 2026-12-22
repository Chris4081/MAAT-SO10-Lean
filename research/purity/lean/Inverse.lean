import ColumnCost
noncomputable section
namespace Columns
open scoped InnerProductSpace
set_option maxHeartbeats 6500000
-- Avoid constructing or diagonalising the inverse.
theorem splitCost (r k a z u v w t : ℝ) (hr : 0 ≤ r) (hk : r < k)
    (ht : t*(k-r+r*a)=k-r) (hd : 0 < k-r+r*a)
    (h : v^2 ≤ u^2+(1-t)^2*z^2) (g : w^2=t^2*z^2*a) :
    r*(v+w)^2 ≤ k*u^2+loss r k a*z^2 := by
  have kk : 0 ≤ k := hr.trans hk.le
  have l : (k-r)*loss r k a = r*k*a*t := by
    have e : loss r k a*(k-r+r*a)=r*k*a := div_mul_cancel₀ _ hd.ne'
    calc
      _ = t*(k-r+r*a)*loss r k a := by rw [ht]
      _ = _ := by rw [mul_comm t, mul_assoc, mul_comm t, ← mul_assoc, mul_comm (k-r+r*a)]; rw [e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hk)
  have ex : (k-r)*k*(1-t)^2+r*k*t^2*a=(k-r)*loss r k a := by
    rw [l]
    linarith only [congrArg (fun x => k*(1-t)*x) ht]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr hk.le) kk),
    congrArg (fun x => r*k*x) g,congrArg (fun x => x*z^2) ex,sq_nonneg ((k-r)*v-r*w)]

theorem contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (contract : ∀ z, ‖T z‖ ≤ ‖z‖) (b u : E)
    (z : ℂ) (un : ‖b‖=1) (orth : ⟪b,u⟫_ℂ=0) (r k : ℝ) (hr : 0 ≤ r) (hk : r < k) :
    r*‖T (z • b+u)‖^2 ≤ k*‖u‖^2+loss r k (‖T b‖^2)*‖z‖^2 := by
  let t := (k-r)/(k-r+r*‖T b‖^2)
  have den : 0 < k-r+r*‖T b‖^2 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hk) (mul_nonneg hr (sq_nonneg _))
  have ht : t*(k-r+r*‖T b‖^2)=k-r := div_mul_cancel₀ _ den.ne'
  let X := (((1-t:ℝ):ℂ)*z) • b
  let Y := ((t:ℂ)*z) • b
  have h : ‖T (X+u)‖^2 ≤ ‖u‖^2+(1-t)^2*‖z‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (contract _ ) 2).trans
    have o : ⟪X,u⟫_ℂ=0 := by unfold X; rw [inner_smul_left,orth,mul_zero]
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero X u o]
    simp only [← sq,X,norm_smul,norm_mul,un,mul_one,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact le_of_eq (add_comm _ _)
  have g : ‖T Y‖^2 = t^2*‖z‖^2*‖T b‖^2 := by
    simp only [Y,map_smul,norm_smul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have e : z • b+u=X+u+Y := by
    unfold X Y
    rw [add_right_comm,← add_smul]
    push_cast
    congr 2
    ring
  rw [e,map_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hr).trans
    (splitCost _ _ _ _ _ _ _ _ hr hk ht den h g)
#print axioms splitCost
#print axioms contraction
end Columns
