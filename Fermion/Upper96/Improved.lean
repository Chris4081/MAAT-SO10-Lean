import Upper96.Adaptive
import Upper96.Window
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion MAAT.Heavy MAAT.Fock.Cut
set_option maxHeartbeats 3200000

theorem adaptive_upper (X : Four) (n : N X=1) :
    2*(wedgeSq X-en (core X)) ≤ Z X +
      ((1-T X 6 6)^2+(1-T X 7 7)^2+(1-T X 8 8)^2+(1-T X 9 9)^2) := by
  have e (i : Axis) : en (put i (oct0 X)) ≤ (1-T X i i)^2 := by
    rw [slice_complement,← n]; exact hodge_one X i
  rw [overlap]
  exact add_le_add (le_refl _) (add_le_add (add_le_add (add_le_add (e _) (e _)) (e _)) (e _))

theorem full9575 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 95.75/972 := by
  obtain ⟨M,t,inp,Y,ny,dd,v9,wy,eq,v0,v1,v2,v3⟩ := data X n p
  by_contra! h
  have claim : 37.75/27 ≤ wedgeSq X := by linarith only [h,inp.2.2.2.1]
  have low := Cap.floor Y 5 ny dd (by rwa [wy])
  rw [v9] at low
  have wt := weighted Y ny 0.394 (by norm_num) (by norm_num)
  have bd := adaptive_upper Y ny
  rw [Cut.H,v0,v1,v2,v3,eq] at wt
  rw [wy,eq,v0,v1,v2,v3] at bd
  obtain ⟨f,g,_,_⟩ := totals Y
  have oh (i : ℕ) : 0 ≤ massAt Y i := nn _
  have o : 0 ≤ O Y := add_nonneg (oh 3) (oh 1)
  have hi : O Y ≤ 1 := by unfold O; linarith only [ny,f,g,oh 0,oh 2,oh 4]
  exact exclude inp claim low o hi wt (band_cap Y ny 14 (by norm_num)) bd

theorem bracket9575 :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 95.75/972 := by
  obtain ⟨m,hm,lo,_⟩ := real_bracket
  refine ⟨m,hm,lo,?_⟩
  obtain ⟨x,⟨n,p⟩,rfl⟩ := hm.1
  exact full9575 x n p

end MAAT.Fock.Cap
