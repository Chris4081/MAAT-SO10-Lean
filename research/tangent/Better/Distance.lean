import Better.Price
import Better.Relative
import Better.Far

noncomputable section
namespace Better
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91 DeletionFock16
set_option maxHeartbeats 5600000

theorem sufficient (y : Input) (n : ∑ i, ‖y i‖^2 = 1)
    {B : ℝ} (pos : 0 ≤ B) (small : B ≤ 0.00702)
    (e : error (load y)+0.8*(mass first (load y) 0-1/2)^2 ≤ 0.52*B)
    (nn : 0 < ‖shrink (load y)‖^2)
    (u a b C : ℝ) (low : 0 ≤ u) (mass0 : 2*u^2 ≤ mass first (load y) 0)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : 10*b*(4+a^2)^2 ≤ 16*(1-a^2)^2)
    (hB : (22/3)*1.71*B ≤ b)
    (hC : 2*5*(6/(1+a)^2+1)*(55/12)*0.95 ≤ (1+u)*C) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U y i - starState i‖^2) ≤ C*B := by
  let N := ‖shrink (load y)‖^2
  have en : N = 1-8/9*mass first (load y) 0 := by
    unfold N
    rw [shrink_norm,load_norm,n]
  obtain ⟨e1,e2⟩ := relative_charge pos small en e
  have cap : 22/3*error (load y) ≤ b*N^2 := by
    linarith only [e2,mul_le_mul_of_nonneg_right hB (sq_nonneg N)]
  obtain ⟨U,s,hu,z,o,l,q,d⟩ := fit y n (scale_model y a b ha ha' hab cap nn)
  have f : u ≤ s := le_of_sq_le_sq (by linarith only [mass0,l]) z
  have k : 0 ≤ 5*(6/(1+a)^2+1)*(55/12) := by positivity
  have t : 1-s^2 ≤ 5*(6/(1+a)^2+1)*(55/12)*0.95*B := by
    apply le_of_mul_le_mul_left _ (show 0 < N from nn)
    change N * (1-s^2) ≤ _ at q
    linarith only [q,mul_le_mul_of_nonneg_left e1 k]
  refine ⟨U,hu,d.trans_le ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  linarith only [t,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr o),
    mul_le_mul_of_nonneg_right hC pos]

theorem floor_cost (y : Input) (n : ∑ i, ‖y i‖^2 = 1)
    (u : ℝ) (mass0 : 2*u^2 ≤ mass first (load y) 0) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U y i - starState i‖^2) ≤ 2*(1-u) := by
  obtain ⟨V,hv,b⟩ := cycle y
  have l : u ≤ overlap (Cut16.move V y) :=
    le_of_sq_le_sq (by unfold overlap;linarith only [mass0,b]) (norm_nonneg _)
  obtain ⟨U,hu,d⟩ := align _ ((Cut16.norm_preserved V hv y).trans n)
  refine ⟨comp U V,comp_unitary _ _ hu hv,?_⟩
  rw [move_comp,d]
  linarith only [l]

theorem geometric (y : Input) (n : ∑ i, ‖y i‖^2 = 1)
    (tr : (∑ i, CPair.occ (load y) i ^ 2) = 56/27) (hi : FourCut.occupation (load y) ≤ 8/3)
    {B : ℝ} (b : B = 27*(31/27-CPair.wt (CPair.coeff (load y)))+
      (224/9)*(8/3-FourCut.occupation (load y)))
    (pos : 0 ≤ B) (lo : 2.653 ≤ FourCut.occupation (load y)) (small : B ≤ 0.010) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U y i - starState i‖^2) ≤ 150*B := by
  have ny := (load_norm y).trans n
  obtain ⟨a,w,_⟩ := wide_sharp _ (load_grade _) ny hi lo b small
  rcases le_total B 0.00702 with h|h
  · have e := error52 _ (load_grade _) ny tr hi lo b small
    exact sufficient y n pos h e (by linarith only [w]) 0.4735 0.22 0.0881 150
      (by norm_num) (by linarith only [a]) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h]) (by norm_num)
  · obtain ⟨U,hu,r⟩ := floor_cost y n 0.4735 (by linarith only [a])
    exact ⟨U,hu,by linarith only [r,h]⟩

theorem near88 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (small : budget x ≤ 0.00125) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 88*budget x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have lo : 2.66 ≤ FourCut.occupation (load y) := by
    rw [show FourCut.occupation (load y) = L₄ x from l]
    linarith only [control x n p,small,v.1]
  have b : budget x = 27*(31/27-CPair.wt (CPair.coeff (load y))) +
      224/9*(8/3-FourCut.occupation (load y)) := by
    unfold y budget
    rw [v.1,Attack91.score x n p,l,w];ring
  have z : 0 ≤ budget x := le_trans (by unfold distanceSq;positivity) (control x n p)
  obtain ⟨a,r⟩ := (frame_sharp _ hx ny hi lo b (by linarith only [small])).2.2 small
  have e := error52 _ hx ny (by rw [tr,p];norm_num) hi (by linarith only [lo]) b
    (by linarith only [small])
  obtain ⟨U,hu,h⟩ := sufficient y ((Cut16.norm_preserved R hr x).trans n) z
    (by linarith only [small]) e (by linarith only [r]) 0.49 0.74 0.0157 88
    (by norm_num) (by linarith only [a]) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [small]) (by norm_num)
  refine ⟨comp U R,comp_unitary _ _ hu hr,?_⟩
  rw [move_comp];exact h

end Better
#check Better.sufficient
#print axioms Better.sufficient
#check Better.floor_cost
#print axioms Better.floor_cost
#check Better.geometric
#print axioms Better.geometric
#check Better.near88
#print axioms Better.near88
