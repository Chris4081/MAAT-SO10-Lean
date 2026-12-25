import Seven.SpecRaise

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91
open DeletionFock16 (phase phase_norm)
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def trial (u : ℝ) := (u-56/27)^2 + 1.7744*(u-56/27)
def reserve (W : ℝ) := W*(W-23/27) - 0.00008 - 0.2275^2

theorem lightTrial {u W : ℝ} (low : 0.67475 ≤ u) (hi : u ≤ 1.699) (w : 31/27 ≤ W) :
    trial u + 0.3934*(9/5)*W ≤ reserve W := by
  unfold trial reserve
  linarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi),low,hi,w,sq_nonneg (W-31/27)]

theorem midTrial {u W : ℝ} (low : 1.699 ≤ u) (hi : u ≤ 2.2235) (w : 31/27 ≤ W) :
    trial u ≤ reserve W := by
  unfold trial reserve
  linarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi),hi,w,sq_nonneg (W-31/27)]

theorem heavyTrial {u W : ℝ} (low : 2.2235 ≤ u) (hi : u ≤ 2.3716) (w : 31/27 ≤ W) :
    trial u ≤ reserve W + (1967/6967)*(W-(u-56/27)+0.2275)^2 := by
  have b : 0 ≤ W-(u-56/27)+0.2275 - (31/27-(2.3716-56/27)+0.2275) := by linarith only [hi,w]
  unfold trial reserve
  linarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi),hi,w,
    sq_nonneg (W-31/27),b,sq_nonneg (W-(u-56/27)+0.2275-(31/27-(2.3716-56/27)+0.2275))]

theorem heavyYoung (c d : ℂ) (a : ℝ) :
    (1967/6967)*a^2*‖d‖^2 ≤ ‖c-(a:ℂ)*conj d‖^2 + 0.3934*‖c‖^2 := by
  have e := sq_nonneg ‖c-((a*(5000/6967):ℝ):ℂ)*conj d‖
  rw [crossNorm] at e ⊢
  linarith only [e]

theorem lossPiece (x : Input) (n : N x = 1) (w : 31/27 ≤ W x)
    (bounds : ∀ A : Finset Orb, A.card = 4 → 0.67475 ≤ occSum x A ∧ occSum x A ≤ 2.3716)
    (A : Finset Orb) :
    trial (occSum x A)*‖load x A‖^2 + (0.3934*(9/5)*W x)*‖light x 1.699 A‖^2 ≤
      reserve (W x)*‖load x A‖^2 +
      ‖phase Aᶜ * gradient6 x Aᶜ - (((alpha x 1 A + 0.2275) : ℝ) : ℂ)*conj (load x A)‖^2 +
      0.3934*‖raised x 1.699 Aᶜ‖^2 := by
  have u := sq_nonneg ‖phase Aᶜ * gradient6 x Aᶜ - (((alpha x 1 A + 0.2275) : ℝ) : ℂ)*conj (load x A)‖
  have v := sq_nonneg ‖raised x 1.699 Aᶜ‖
  by_cases a : A.card = 4
  · obtain ⟨hl,hu⟩ := bounds A a
    by_cases sm : occSum x A ≤ 1.699
    · have eq : light x 1.699 A = load x A := by simp [light,sm]
      rw [eq]
      linarith only [u,v,mul_le_mul_of_nonneg_right (lightTrial hl sm w) (sq_nonneg ‖load x A‖)]
    have eq : light x 1.699 A = 0 := by simp [light,sm]
    rw [eq,norm_zero]
    by_cases mid : occSum x A ≤ 2.2235
    · linarith only [u,v,mul_le_mul_of_nonneg_right (midTrial (le_of_not_ge sm) mid w)
        (sq_nonneg ‖load x A‖)]
    have lc := le_of_not_ge mid
    have e := heavyYoung (phase Aᶜ * gradient6 x Aᶜ) (load x A) ((alpha x 1 A + 0.2275))
    rw [norm_mul,phase_norm,one_mul] at e
    rw [←raisedMatch x n w 1.699 A a (by linarith only [lc])]
    unfold alpha at e ⊢
    linarith only [e,mul_le_mul_of_nonneg_right (heavyTrial lc hu w) (sq_nonneg ‖load x A‖)]
  · have eq : light x 1.699 A = 0 := by simp [light,load_grade x A a]
    rw [eq,norm_zero,load_grade x A a,norm_zero]
    rw [load_grade x A a] at u
    linarith only [u,v]

end Seven
#check Seven.lightTrial
#print axioms Seven.lightTrial
#check Seven.midTrial
#print axioms Seven.midTrial
#check Seven.heavyTrial
#print axioms Seven.heavyTrial
#check Seven.heavyYoung
#print axioms Seven.heavyYoung
#check Seven.lossPiece
#print axioms Seven.lossPiece
