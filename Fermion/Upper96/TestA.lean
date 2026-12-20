import Upper96.Projection
import Upper96.Relaxation
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem projection {X : Four} {t : Axis → ℝ} (hd : TM X=Matrix.diagonal t)
    (n : N X=1) {μ ν : ℝ}
    (st : ∀ Z, fderiv ℝ wedgeSq X Z + μ*fderiv ℝ S X Z + ν*fderiv ℝ N X Z = 0) :
    br (mix (Cut.block X 0) (Cut.block X 4)) (core X) =
      2*massAt X 4*(wedgeSq X + μ*(S X-Cut.H X)) ∧
    massAt X 4*(wedgeSq X + μ*(S X-Cut.H X))^2 ≤ massAt X 0*en (core X) := by
  have ep := st X
  have r : br (weightedOp X (amp0 X)) (amp0 X) = S X := by
    have e := tangent hd n
    rw [center_amp,br_sub,br_smul,← en,amp_norm,n,mul_one] at e
    exact sub_eq_zero.mp e
  rw [along (strictN X) (dnorm X X),along (strictW X) (dwedge X X),
    along (strictS X) (dtrace hd X),r,self_mix,br_smul,← en,oct_norm,← en,amp_norm,n] at ep
  have q := st (Cut.block X 4)
  rw [along (strictN X) (dnorm X _),along (strictW X) (dwedge X _),
    along (strictS X) (dtrace hd _),(first_sector X).1,(first_sector X).2,first_product] at q
  have u : br (mix (Cut.block X 0) (Cut.block X 4)) (core X) =
      2*massAt X 4*(wedgeSq X + μ*(S X-Cut.H X)) := by
    linarith only [q,congrArg (fun t : ℝ => t*massAt X 4) ep]
  refine ⟨u,?_⟩
  have a : 0 ≤ massAt X 4 := nn _
  rcases a.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (nn _) (en_pos _)
  have f : en (mix (Cut.block X 0) (Cut.block X 4)) ≤ 4*massAt X 0*massAt X 4 := by_head X _
  have cs := br_cs (mix (Cut.block X 0) (Cut.block X 4)) (core X)
  rw [u] at cs
  apply le_of_mul_le_mul_left _ h
  linarith only [cs,mul_le_mul_of_nonneg_right f (en_pos (core X))]

theorem obstruction_fails :
    (1/12:ℝ)*(7921/10000) < 4/9*(29/25+264933/220000*(56/27-8/3))^2 ∧
    (1/6:ℝ)*(25/27) = 1/2*(31/27+1*(56/27-8/3))^2 := by norm_num

end MAAT.Fock.Cap
