import Coupled.Full
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma norm2_nn (v : Coeff) : 0 ≤ norm2 v := by unfold norm2; positivity

lemma kbound {w : Coeff} (hw : skew w) {x : Space} (z : kill w (kill w x)=0) :
    en (kill w x) ≤ norm2 w * en x := by
  rcases (en_pos (kill w x)).eq_or_lt with a|a
  · rw [← a]; exact mul_nonneg (norm2_nn _) (en_pos _)
  apply le_of_mul_le_mul_left _ a
  have b := br_cs (make w (kill w x)) x
  rw [dual_pair] at b
  have t := mul_le_mul_of_nonneg_right (make_bound0 hw z) (en_pos x)
  unfold en at *
  linarith only [b,t]

lemma go_down (v : Coeff) {x : Space} (h : direct.level 4 x) :
    direct.level 2 (make v x) := by
  have he (i j : Axis) : ∑ k, put k (take k (take i (take j x))) =
      (↑(2:ℕ):ℝ) • (take i (take j x)) := direct.lower (direct.lower h j) i
  change ∑ k, put k (take k (make v x)) = _
  unfold make rowTake
  simp only [map_smul,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.smul_sum,he]
  simp only [smul_smul]
  ring_nf

lemma direct_four {v : Coeff} (hv : skew v) {x : Space} (h : direct.level 4 x) :
    en (kill v x) ≤ norm2 v * en x + en (make v x)/2 := by
  let y := make v x
  have a : ∑ i, en (take i y) = (↑(2:ℕ):ℝ)*en y := direct.energy (go_down v h)
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl fun k _ => pyth k y
  rw [Finset.sum_add_distrib,a,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at total
  norm_num at total
  have e : ∑ i, br (put i y) (rowTake v i x) = 2*en y := by
    simp_rw [coadj]
    rw [← br_sum]
    change _ = 2*br (make v x) y
    conv_rhs => rhs; lhs; unfold make
    rw [br_smul];ring
  have p := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    en_pos (put i y - (4:ℝ) • rowTake v i x)
  simp only [expand_en,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,e] at p
  have c := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => row_pyth v i x
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at c
  have g := commutator hv x
  unfold norm2 at *
  dsimp only [y] at *
  linarith only [c,p,total,g]

lemma riesz (X : Four) {v : Coeff} (hv : skew v) (cv : cross v) :
    2*en (kill v (amp0 (F X))) ≤ 3*norm2 v * N (F X) := by
  let x := amp0 (F X)
  have a : (∑ i : Axis, if 6 ≤ i.val then en (take i x) else 0) = N (F X) := by
    rw [top_sum]
    have h := graded X 1
    norm_num [Cut.H,massAt,one_mass] at h
    have hh (i : Axis) : en (take i x)=br (mask i x) x := by
      rw [en,adj]; congr 1; funext s; exact put_take_at i x s
    simp only [hh]
    exact h
  have c := controlled hv cv (make v x) (fun i => take i x) false
  simp only [decide_eq_false_iff_not,not_lt,a] at c
  rw [← neg_sq,← inner_pair hv cv,← en] at c
  have b : en (make v x) ≤ norm2 v * N (F X) := by
    rcases (en_pos (make v x)).eq_or_lt with g|g
    · rw [← g];exact mul_nonneg (norm2_nn _) (nn _)
    apply le_of_mul_le_mul_left _ g
    linarith only [c]
  have z := direct_four hv (amp0_level (F X))
  rw [amp_norm] at z
  unfold x at b
  linarith only [z,b]

end MAAT.Fock.Cap.AB
