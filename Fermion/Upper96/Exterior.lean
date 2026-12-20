import Upper96.Sector
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Heavy MAAT.Cone MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

lemma six_cost {w : Coeff} (h : inside w) (x : Space) :
    2*en (kill w x) ≤ 3*∑ i, en (rowPut w i x) := by
  let y := kill w x
  have row (i : Axis) : 6*term w x i ≤ 9*en (rowPut w i x) +
      (if i.val<6 then (1:ℝ) else 0)*en y := by
    split
    · have a := en_pos (take i y - (-3:ℝ) • rowPut w i x)
      rw [expand_en,br_flip] at a
      rw [term_other]
      change 6 * -br (rowPut w i x) (take i y) ≤ _
      linarith only [a,pyth i y,en_pos (put i y)]
    · rename_i hi
      have z (u : Space) : rowPut w i u = 0 := by simp [rowPut,h i _ (le_of_not_gt hi)]
      simp [term,z,en,br]
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i
  have six : ∑ i : Axis, (if i.val<6 then (1:ℝ) else 0) = 6 := by
    simp only [Axis,Fin.sum_univ_succ]; norm_num
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,six] at sum
  have eq : ∑ i, term w x i = 2*en y := by
    unfold term
    rw [← br_sum]
    change _ = 2*br (kill w x) (kill w x)
    conv_rhs => rhs; lhs; unfold kill
    rw [br_smul]; ring
  rw [eq] at sum
  exact show 2*en y ≤ _ from by linarith only [sum]

lemma gain {w : Coeff} (hw : skew w) (h : inside w) (x : Space)
    (hz : kill w (kill w x) = 0) : 3*en (make w x) ≤ 4*norm2 w*en x := by
  have m : en (kill w x) ≤ norm2 w * en x := by
    rcases (en_pos (kill w x)).eq_or_lt with a|a
    · rw [← a]; exact mul_nonneg (by unfold norm2; positivity) (en_pos _)
    apply le_of_mul_le_mul_left _ a
    have cs := br_cs (make w (kill w x)) x
    rw [dual_pair] at cs
    have b := mul_le_mul_of_nonneg_right (make_bound0 hw hz) (en_pos x)
    unfold en at *
    linarith only [cs,b]
  linarith only [m,six_cost h x,commutator hw x]

lemma swap (X Y : Four) (v : Space) :
    br (eat X v) (amp0 Y) = br (eat Y v) (amp0 X) := by
  have comm : eat Y (eat X v) = eat X (eat Y v) := by
    have hh (i : Axis) (z : Space) : eatLin Y (take i z) = take i (eatLin Y z) := eat_take Y i z
    change eatLin Y (eat X v) = eat X (eatLin Y v)
    simp only [eat,map_smul,map_sum,hh]
  rw [br_flip,amp_br,comm,← amp_br,br_flip]

lemma core_dual (X : Four) :
    ∃ w, skew w ∧ inside w ∧ make w full=core X ∧ norm2 w=en (core X) := by
  have h := duality (core_level X) (m:=2) rfl
  exact ⟨dual2 (core X),dual_skew _,dual_inside X,dual_inverse h,dual_norm h⟩

lemma middle (X : Four) :
    3*br (oct0 (Cut.block X 2)) (core X)^2 ≤ 4*(massAt X 2)^2*en (core X) := by
  obtain ⟨w,hw,h,eq,n⟩ := core_dual X
  have a := gain hw h _ (kill2 X hw h)
  rw [← eat_make,eq,n,dual4_norm] at a
  rw [oct_br,massAt]
  have b := br_cs (eat (Cut.block X 2) (core X)) (amp0 (Cut.block X 2))
  rw [amp_norm] at b
  linarith only [b,mul_le_mul_of_nonneg_right a (nn (Cut.block X 2))]

lemma odd (X : Four) :
    br (mix (Cut.block X 3) (Cut.block X 1)) (core X)^2 ≤
      4*massAt X 3*massAt X 1*en (core X) := by
  obtain ⟨w,hw,h,eq,n⟩ := core_dual X
  have a := make_bound0 hw (kill3 X hw h)
  rw [← eat_make,eq,n,dual4_norm] at a
  rw [mix_br,swap (Cut.block X 1),massAt,massAt]
  have b := br_cs (eat (Cut.block X 3) (core X)) (amp0 (Cut.block X 1))
  rw [amp_norm] at b
  linarith only [b,mul_le_mul_of_nonneg_right a (nn (Cut.block X 1))]

end MAAT.Fock.Cap
