import Connect.NearModel

noncomputable section
namespace Connect
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91 DeletionFock16 CPair Better YangOrbit Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem mediumModel (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    {D : ℝ} (pos : 0 ≤ D) (small : D ≤ 1/11500)
    (e : error (load x)+0.8*(mass first (load x) 0-1/2)^2 ≤ 0.52*(28*D))
    (nn : 0.5104 ≤ ‖shrink (load x)‖^2) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load (Cut16.move U x))‖^2 = ‖shrink (load x)‖^2 ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 400*D := by
  let y := shrink (load x)
  let w := mask y
  have en : ‖y‖^2 = 1-8/9*mass first (load x) 0 := by unfold y;rw [shrink_norm,load_norm,n]
  obtain ⟨e1,e2⟩ := relative_charge (B:=28*D) (by positivity) (by linarith only [small]) en e
  have gp : 0 < ‖y‖^2 := lt_of_lt_of_le (by norm_num) nn
  have cap : 22/3*error (load x) ≤ 0.0306*(‖y‖^2)^2 := by
    linarith only [e2,mul_le_mul_of_nonneg_right small (sq_nonneg (‖y‖^2)),sq_nonneg (‖y‖^2)]
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,keep,et,en'⟩ := nearTransport x w hw (mask_cross _) c
  have ub : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ 0.0306*(∑ i, d i^2)^2 := by
    rw [sw,weightedSquare,en']
    exact square_charge x cap gp
  obtain ⟨r,dist⟩ := flat_distance_small (shrink (load (Cut16.move U x))) d hd nd c 0.626 0.0306
    (by norm_num) (by norm_num) (by norm_num) ub
  rw [sw,et,en'] at dist
  refine ⟨U,r,hu,keep,?_⟩
  apply le_of_mul_le_mul_left _ gp
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  linarith only [mul_le_mul_of_nonneg_left dist gp.le,h,e1,mul_nonneg pos gp.le]

theorem mediumObtain (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/11500) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       (mass first (load (Cut16.move U x)) 0-1/2)^2 ≤ 8*distanceSq x ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 400*distanceSq x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have dist : distanceSq x = 8/9*(8/3-FourCut.occupation (load y)) := by
    unfold y;rw [v.1,l]
  have ch : 31/27 ≤ CPair.wt (CPair.coeff (load y)) := by
    unfold y;linarith only [Attack91.score x n p,q,w]
  let B := 27*(31/27-CPair.wt (CPair.coeff (load y))) + 224/9*(8/3-FourCut.occupation (load y))
  have b : B ≤ 28*distanceSq x := by unfold B; linarith only [ch,dist]
  have lo : 2.653 ≤ FourCut.occupation (load y) := by linarith only [dist,small]
  have sp : B ≤ 0.010 := by linarith only [b,small]
  have nn := (wide_sharp _ hx ny hi lo rfl sp).2.1
  have e0 := error52 _ hx ny (by rw [tr,p];norm_num) hi lo rfl sp
  have e : error (load y)+0.8*(mass first (load y) 0-1/2)^2 ≤ 0.52*(28*distanceSq x) :=
    e0.trans (mul_le_mul_of_nonneg_left b (by norm_num))
  have nn' := (Cut16.norm_preserved R hr x).trans n
  obtain ⟨U,r,hu,keep,h⟩ := mediumModel y nn' (by linarith only [hi,dist]) small e nn
  refine ⟨comp U R,r,comp_unitary _ _ hu hr,?_⟩
  rw [move_comp]
  refine ⟨?_,h⟩
  have j := wide_charge _ hx ny hi (by linarith only [dist,small]) (B:=28*distanceSq x + 31 - 27*CPair.wt (CPair.coeff (load y)))
    (by linarith only [dist]) (by linarith only [small,ch])
  rw [shrink_norm,shrink_norm,load_norm,Cut16.norm_preserved U hu y,←load_norm] at keep
  have ma : mass first (load (Cut16.move U y)) 0 = mass first (load y) 0 := by linarith only [keep]
  change (mass first (load (Cut16.move U y)) 0 - 1/2)^2 ≤ _
  rw [ma]
  linarith only [hi,j,ch,FourCut.nonneg (load y) 1,FourCut.nonneg (load y) 3,dist]

end Connect
#check Connect.mediumModel
#print axioms Connect.mediumModel
#check Connect.mediumObtain
#print axioms Connect.mediumObtain
