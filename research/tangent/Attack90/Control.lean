import Attack91.Obstruction
import Proj91.Weights

/-! A rational obstruction to extending the spectral and weighted-projection
relaxation by moving the threshold alone. These numbers specify no field. -/
namespace Attack90
open Attack91
set_option maxHeartbeats 4200000

theorem spectrum_control :
    cuts (678/1035) (678/1035) (678/1035) (678/1035) (298/1035) (298/1035)
      (298/1035) (298/1035) (118/1035) (118/1035) := by
  norm_num [cuts,Spec91.bound0,Spec91.bound1,Spec91.bound2]

theorem data_control : BFProj.Data 0.974 0 (904/345) := by
  refine ⟨321/690,0,262/690,0,107/690,0,0,1.154,0,0.537,0,0,0,0,?_⟩
  norm_num
  convert common_test using 1
  norm_num

theorem all_weights (A B C D E τ b r l h σ : ℝ)
    (a0 : 0 < A) (b0 : 0 < b)
    (cond : 1/A+τ^2/b ≤ E) (rp : 0 < r)
    (test : Proj91.fit A B C D E r l h)
    (cg : ∀ q g, BFProj.Common q g → q+σ*g^2 ≤ C) :
    0.974 + τ*r*0 ≤ E - l*(904/345) - h*(2*(452/345)-904/345) := by
  obtain ⟨a,_,_,_,c,_⟩ := test
  have t : 1/A ≤ E := le_trans (le_add_of_nonneg_right (by positivity)) cond
  have q := (div_le_iff₀ a0).mp t
  have aa : A ≤ E-4*l := by
    rwa [mul_assoc A, ←mul_pow,mul_inv_cancel₀ rp.ne',one_pow,mul_one] at a
  rw [mul_assoc C, ←mul_pow,mul_inv_cancel₀ rp.ne',one_pow,mul_one] at c
  have u : 0.537 ≤ 321/690*A+107/690*E := by
    apply le_of_sq_le_sq _ (by have := (one_div_pos.mpr a0).trans_le t; positivity)
    linarith only [sq_nonneg (321/690*A-107/690*E),q]
  linarith only [aa,c,cg _ _ common_test,u]

theorem split_control :
    let y := Real.sqrt (32/27-0.974^2)
    32/27 = (0.974:ℝ)^2 + 0^2 + y^2 ∧ 0^2+2*y^2 ≤ (4-904/345)^2/4 ∧
    6*((0:ℝ)^2+2*0.974^2) ≤ (2+904/345)^2 ∧ 12*(0.974:ℝ)^2 ≤ (6-904/345)^2 := by
  dsimp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 32/27-0.974^2)]
  norm_num

end Attack90
#print axioms Attack90.spectrum_control
#print axioms Attack90.all_weights
#print axioms Attack90.data_control
#print axioms Attack90.split_control
