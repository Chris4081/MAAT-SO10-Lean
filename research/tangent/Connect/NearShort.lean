import Connect.NearExtra

/- The same tilt as in NearExtra on a smaller interval allows a narrower
   range for the five pair strengths, hence a stronger projection. -/
noncomputable section
namespace Connect
open BFProj Fock16 Holes16 Fields16 DeletionFock16 Purity16 Better
open Paper16 Orbit16 Orbit89 Dual89 Attack91 CPair YangOrbit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem shortModel (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    {D : ℝ} (pos : 0 ≤ D) (small : D ≤ 1/70000)
    (e : error (load x)+0.8*(mass first (load x) 0-1/2)^2 ≤ 11.05*D)
    (nn : 0.529 ≤ ‖shrink (load x)‖^2) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load (Cut16.move U x))‖^2 = ‖shrink (load x)‖^2 ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 248*D := by
  let y := shrink (load x)
  let w := mask y
  let t := mass first (load x) 0-1/2
  have en : ‖y‖^2 = 5/9-8/9*t := by unfold y t;rw [shrink_norm,load_norm,n];ring
  have u : 11.05 ≤ 19.93*‖y‖^2 + 6800*t^2 := by
    rw [en]
    linarith only [sq_nonneg (t-19.93*4/(9*6800))]
  have e1 : error (load x) ≤ 19.93*D*‖y‖^2 := by
    change error _ + 0.8*t^2 ≤ _ at e
    linarith only [e,mul_le_mul_of_nonneg_right u pos,mul_le_mul_of_nonneg_right small (sq_nonneg t),sq_nonneg t]
  have gp : 0 < ‖y‖^2 := lt_of_lt_of_le (by norm_num) nn
  have cap : 22/3*error (load x) ≤ 0.0040*(‖y‖^2)^2 := by
    change 0.529 ≤ ‖y‖^2 at nn
    linarith only [e1,mul_le_mul_of_nonneg_right small gp.le,mul_le_mul_of_nonneg_right nn gp.le,gp]
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,keep,et,en'⟩ := nearTransport x w hw (mask_cross _) c
  have ub : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ 0.0040*(∑ i, d i^2)^2 := by
    rw [sw,weightedSquare,en']
    exact square_charge x cap gp
  obtain ⟨r,dist⟩ := flat_distance_small (shrink (load (Cut16.move U x))) d hd nd c 0.872 0.0040
    (by norm_num) (by norm_num) (by norm_num) ub
  rw [sw,et,en'] at dist
  refine ⟨U,r,hu,keep,?_⟩
  apply le_of_mul_le_mul_left _ gp
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  linarith only [mul_le_mul_of_nonneg_left dist gp.le,h,e1,mul_nonneg pos gp.le]

theorem shortObtain (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/70000) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       (mass first (load (Cut16.move U x)) 0-1/2)^2 ≤ 8*distanceSq x ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 248*distanceSq x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have dist : distanceSq x = 8/9*(8/3-FourCut.occupation (load y)) := by
    unfold y;rw [v.1,l]
  have ch : 31/27 ≤ CPair.wt (CPair.coeff (load y)) := by
    unfold y;linarith only [Attack91.score x n p,q,w]
  obtain ⟨e,nn⟩ := extraFrame _ hx ny (by rw [tr,p];norm_num) hi dist ch (by linarith only [small])
  have nn' := (Cut16.norm_preserved R hr x).trans n
  obtain ⟨U,r,hu,keep,h⟩ := shortModel y nn' (by linarith only [hi,dist]) small e nn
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

theorem shortChallenge (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/70000) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 670*distanceSq x :=
  nearLift x n (H:=22) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (shortObtain x n p q small)
    (by linarith only [small]) (by linarith only [small]) (by norm_num)

end Connect
#check Connect.shortModel
#print axioms Connect.shortModel
#check Connect.shortObtain
#print axioms Connect.shortObtain
#check Connect.shortChallenge
#print axioms Connect.shortChallenge
