import FourthCheck.Outer
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma commuteK (w v : Coeff) (x : Space) :
    kill w (kill v x)=kill v (kill w x) := by
  have t (i : Axis) (y : Space) : put i (kill v y) = kill v (put i y) := by
    simp only [kill,rowPut,map_smul,map_sum,put_put i,map_neg,neg_neg]
  have z (i j : Axis) : put j (put i (kill v x))=kill v (put j (put i x)) := by rw [t,t]
  let op : Op := (2:ℝ)⁻¹ • ∑ i, ∑ j, v i j • ((put j).comp (put i))
  have hv (a : Space) : op a=kill v a := by
    simp [op,LinearMap.sum_apply,kill,rowPut]
  have hw (a : Space) : kill w a = (2:ℝ)⁻¹ • ∑ i, ∑ j, w i j • put j (put i a) := rfl
  rw [← hv (kill w x),hw,hw]
  simp only [map_sum,map_smul,z]
  simp only [hv]

lemma kadd (w : Coeff) (x y : Space) (r : ℝ) :
    kill w (x-r • y)=kill w x-r • kill w y := by
  simp only [kill,rowPut,map_sub,map_smul,smul_sub,Finset.sum_sub_distrib,
    Finset.smul_sum,smul_comm r]

lemma afterF {w : Coeff} (hw : skew w) (iw : inside w) (X : Four) :
    freeO (kill w (amp0 (F X)))=kill w (amp0 (F X)) ∧
    kill w (kill w (amp0 (F X)))=0 := by
  have h := counts_pair hw iw (freeF X)
  norm_num at h
  refine ⟨h,?_⟩
  let y := kill w (kill w (amp0 (F X)))
  have a : freeO y=(-1:ℝ) • y := by
    have b := counts_pair hw iw (t:=1) (x:=kill w (amp0 (F X))) (by rw [h,one_smul])
    norm_num at b ⊢
    exact b
  have b := free_energy y
  rw [a,br_smul,← en] at b
  have c : 0 ≤ ∑ i : Axis, if i.val<6 then en (put i y) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> first | exact en_pos _ | exact le_rfl
  apply vanishes
  change en y = 0
  linarith only [b,c,en_pos y]

lemma one_hole {v : Coeff} (hv : skew v) (cv : cross v) {x : Space} (a : freeO x=x) :
    en (kill v x) ≤ norm2 v * en x := by
  let y := kill v x
  let p := fun i : Axis => if i.val<6 then rowTake v i y else 0
  let q := fun i : Axis => if i.val<6 then put i x else 0
  have s : ∑ i, br (p i) (q i)=en y := by
    have t := outer_pair hv cv y x
    rw [dual_pair,br_flip] at t
    change _ = br y y
    rw [t]
    apply Finset.sum_congr rfl
    intro i _
    unfold p q
    split <;> simp
  have d : ∑ i, en (q i)=en x := by
    rw [← show (∑ i : Axis, if i.val<6 then en (put i x) else 0)=en x by rw [free_energy,a];rfl]
    apply Finset.sum_congr rfl
    intro i _
    unfold q
    split <;> simp [en]
  have g : ∑ i, en (p i) ≤ norm2 v * en y := by
    rw [← outer_norm hv cv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    unfold p
    split
    · linarith only [row_pyth v i y,en_pos (rowPut v i y)]
    · simp [en]
  have cs := sum_cs p q
  rw [s,d] at cs
  rcases (en_pos y).eq_or_lt with h|h
  · rw [← show 0=en (kill v x) from h]; exact mul_nonneg (norm2_nn _) (en_pos _)
  apply le_of_mul_le_mul_left _ h
  change en y * en y ≤ _
  linarith only [cs,mul_le_mul_of_nonneg_right g (en_pos x)]

lemma project_g {w v : Coeff} (hw : skew w) (iw : inside w) (hv : skew v) (cv : cross v)
    (X : Four) :
    kill w (kill w (kill v (amp0 (F X)))) = 0 ∧
    en (kill w (kill v (amp0 (F X)))) ≤ norm2 w*(norm2 v*N (F X)) := by
  obtain ⟨a,b⟩ := afterF hw iw X
  rw [commuteK w v,commuteK w v,b,show kill v 0=0 by simp [kill,rowPut]]
  refine ⟨rfl,(one_hole hv cv a).trans ?_⟩
  have q := mul_le_mul_of_nonneg_left (kbound hw b) (norm2_nn v)
  rw [amp_norm] at q
  linarith only [q]

end MAAT.Fock.Cap.AB
