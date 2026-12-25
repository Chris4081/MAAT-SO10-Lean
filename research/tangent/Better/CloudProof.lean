import Better.Cloud
import Better.Choice
import Better.Cycle
import Better.Masses

/- Reconstruct the proposed three-way proof independently of the sharper estimates. -/
noncomputable section
namespace Better
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91 DeletionFock16
set_option maxHeartbeats 5500000

theorem fit (x : Input) (n : ∑ i, ‖x i‖^2 = 1) {C : ℝ}
    (model : ∃ (U : Matrix10) (a : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load x)‖^2 * ‖shrink (load (Cut16.move U x))-YangOrbit.representative a‖^2 ≤ C) :
    ∃ (W : Matrix10) (s : ℝ), Unitary16.Unitary W ∧ 0 ≤ s ∧ s ≤ 1 ∧
      mass first (load x) 0/2 ≤ s^2 ∧
      ‖shrink (load x)‖^2 * (1-s^2) ≤ 5*C ∧
      (∑ i, ‖Cut16.move W x i - starState i‖^2) = 2*(1-s) := by
  obtain ⟨U,a,hu,dist⟩ := model
  obtain ⟨c,r⟩ := unshrink5 (Cut16.move U x) a
  obtain ⟨V,hv,b⟩ := cycle x
  obtain ⟨W,s,hw,z,o,l,u,e⟩ := choose x n U V hu hv c
  have left : mass first (load x) 0/2 ≤ s^2 :=
    b.trans (pow_le_pow_left₀ (norm_nonneg _) l 2)
  exact ⟨W,s,hw,z,o,left,by
    linarith only [dist,mul_le_mul_of_nonneg_left (u.trans r) (sq_nonneg ‖shrink (load x)‖)],e⟩

theorem cloud_frame (y : Input) (n : ∑ i, ‖y i‖^2 = 1)
    (tr : (∑ i, CPair.occ (load y) i ^ 2) = 56/27) (hi : FourCut.occupation (load y) ≤ 8/3)
    (lo : 2.66 ≤ FourCut.occupation (load y)) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff (load y)))+(224/9)*(8/3-FourCut.occupation (load y)))
    (pos : 0 ≤ B) (small : B ≤ 0.002) :
    ∃ W : Matrix10, Unitary16.Unitary W ∧
      (∑ i, ‖Cut16.move W y i - starState i‖^2) ≤ 1060*B := by
  have ny := (load_norm y).trans n
  obtain ⟨u,v⟩ := frame_masses _ (load_grade _) ny tr hi lo b small
  obtain ⟨W,s,hw,z,o,l,h,e⟩ := fit y n (scale_distance y)
  refine ⟨W,hw,e.trans_le ?_⟩
  rcases le_total B 0.00125 with sm|mid
  · obtain ⟨q,r⟩ := v sm
    have low : 0.484 ≤ s := le_of_sq_le_sq (by linarith only [q,l]) z
    have f := (frame_small _ (load_grade _) ny tr hi (by linarith only [lo]) b sm).2
    have res : 0 ≤ 1-s^2 := by linarith only [pow_le_pow_left₀ z o 2]
    exact Cloud1060.small pos low (le_refl _) (by
      linarith only [f,h,mul_le_mul_of_nonneg_right r res]) o
  · exact Cloud1060.mid (by linarith only [mid]) (le_of_sq_le_sq (by linarith only [l,u]) z)

theorem stability1060 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*P₂ x + (∑ i, ‖Cut16.move U x i - starState i‖^2)/1060 ≤
        89 + 28*distanceSq x := by
  rcases le_or_gt (budget x) 0.002 with a|a
  · obtain ⟨R,hr,_,_,_,_,_,tr,w,_,l⟩ := frame x n
    let y := Cut16.move R x
    have v := variance x n p
    have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
    have lo : 2.66 ≤ FourCut.occupation (load y) := by
      rw [show FourCut.occupation (load y) = L₄ x from l]
      linarith only [control x n p,a,v.1]
    have b : budget x = 27*(31/27-CPair.wt (CPair.coeff (load y))) +
        224/9*(8/3-FourCut.occupation (load y)) := by
      unfold y budget
      rw [v.1,Attack91.score x n p,l,w];ring
    have nn := (Cut16.norm_preserved R hr x).trans n
    have z : 0 ≤ budget x := le_trans (by unfold distanceSq;positivity) (control x n p)
    have tr' : ∑ i, CPair.occ (load y) i ^ 2 = 56/27 := by
      unfold y
      rw [tr,p];norm_num
    obtain ⟨U,hu,h⟩ := cloud_frame y nn tr' hi lo b z a
    refine ⟨comp U R,comp_unitary _ _ hu hr,?_⟩
    rw [move_comp]
    unfold y budget at h
    linarith only [h]
  · obtain ⟨U,hu,h⟩ := trivial_distance x n
    unfold budget at a
    exact ⟨U,hu,by linarith only [a,h]⟩

theorem reference1060 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (s : Attack91.spectrum x = reference) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 1060*(89-972*P₂ x) := by
  obtain ⟨U,h,e⟩ := stability1060 x n p
  have d := (variance x n p).1
  rw [(endpoint_iff _ n p).mpr s,sub_self,mul_zero] at d
  exact ⟨U,h,by linarith only [d,e]⟩

theorem tensor1060 (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*p₂ ψ + (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2)/1060 ≤
        89 + 28*distanceSq (compress ψ) := by
  have n' : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]; exact n
  obtain ⟨U,h,e⟩ := stability1060 (compress ψ) n' (by rw [P₁,tensor_compress ψ alt,p])
  unfold P₂ Cut16.move at e
  rw [tensor_compress ψ alt] at e
  exact ⟨U,h,e⟩

end Better
#check Better.fit
#print axioms Better.fit
#check Better.cloud_frame
#print axioms Better.cloud_frame
#check Better.stability1060
#print axioms Better.stability1060
#check Better.reference1060
#print axioms Better.reference1060
#check Better.tensor1060
#print axioms Better.tensor1060
