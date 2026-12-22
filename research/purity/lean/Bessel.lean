import Exclude
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace VB
set_option maxHeartbeats 4200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem bessel (T : E →ₗ[ℂ] ℂ) (H D : E) (C : ℝ)
    (bound : ∀ u, ‖T u‖^2 ≤ C*‖u‖^2) (un : ‖H‖=1) (dn : ‖D‖=1)
    (orth : ⟪H,D⟫_ℂ=0) :
    ‖T H‖^2+‖T D‖^2 ≤ C := by
  let s := ‖T H‖^2+‖T D‖^2
  let h := conj (T H) • H
  let d := conj (T D) • D
  have pos : 0 ≤ s := by unfold s; positivity
  have equal : ‖h+d‖^2=s := by
    have orth2 : ⟪h,d⟫_ℂ=0 := by
      unfold h d
      rw [inner_smul_left,inner_smul_right,orth,mul_zero,mul_zero]
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero h d orth2]
    simp [h,d,norm_smul,un,dn,s,sq]
  have val : T (h+d)=(s:ℂ) := by
    unfold h d s
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_comm (conj _),mul_comm (conj _),Complex.mul_conj,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have q := bound (h+d)
  rw [equal,val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos] at q
  rcases pos.eq_or_lt with z|p
  · have hh := bound H
    rw [un] at hh
    change s ≤ C
    linarith only [sq_nonneg ‖T H‖,hh,z]
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact q) p

-- T(D) is the common complex volume functional [JBD]. The two contributions
-- X and Y are measured before any relaxation of the triangle inequality.
theorem projected (T : E →ₗ[ℂ] ℂ) (H D : E) (L r j f ce Z v : ℝ)
    (bound : ∀ u, ‖T u‖^2 ≤ 0.212*L*‖u‖^2) (un : ‖H‖=1) (dn : ‖D‖=1)
    (orth : ⟪H,D⟫_ℂ=0) (hh : ‖T H‖^2 ≤ 0.212-0.19)
    (hi : L ≤ 1) (hr : r^2 ≤ L*(1-L))
    (parts : Pieces L (1+r) 0.14 j f)
    (ce0 : ce^2 ≤ 0.254*0.085) (yy : 0.32 ≤ 2*ce+f) (ff : f ≤ 0.14)
    (jn : 0 ≤ j) (fam : SharedJ.Family (Z^2/(4*0.254*0.14)) (j/0.14) (ce^2/(0.254*0.085)))
    (pos : 0 ≤ v) (hv : v ≤ 2*Real.sqrt 0.0796*‖T H‖+2*Real.sqrt 0.0054*‖T D‖+Z) :
    v < 0.57550 ∧ (58:ℝ)+27*(0.886^2+v^2+0.32^2) < 90.9021 := by
  apply exclude _ _ _ _ _ _ _ _ _ _ _ hi hr parts hh (bessel T H D _ bound un dn orth)
    _ _ ce0 yy ff jn fam pos hv
  · rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  · rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
#print axioms bessel
#print axioms projected
end VB
