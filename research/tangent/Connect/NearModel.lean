import Connect.NearFrame

/- A transport preserving the shrunk norm is needed, since the top-sector
mass cost belongs to the field before changing its orbital frame. -/
noncomputable section
namespace Connect
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91 DeletionFock16 CPair Better YangOrbit Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem nearTransport (x : Paper16.Input) (w : CPair.Form) (hw : CPair.Alt w)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val → w i j = 0) (z : ℂ) :
    ∃ (U : Orbit16.Matrix10) (d : Fin 5 → ℝ), Unitary16.Unitary U ∧
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i ^ 2) = CPair.wt w ∧ CPair.Alt (weighted d) ∧
      ‖shrink (load (Cut16.move U x))‖^2 = ‖shrink (load x)‖^2 ∧
      ‖shrink (load (Cut16.move U x)) - z • make (weighted d) (make (weighted d) vac)‖^2 =
        ‖shrink (load x) - z • make w (make w vac)‖^2 ∧
      ‖make (weighted d) (make (weighted d) vac)‖^2 = ‖make w (make w vac)‖^2 := by
  obtain ⟨U,d,hu,r,block,nn,total,alt⟩ := variable_rotate w hw cross
  have rot (c : ℂ) : Unitary16.act U (tensor (c • make w (make w vac))) =
      tensor (c • make (weighted d) (make (weighted d) vac)) := by
    rw [covariant U w hw c (by rw [r];exact alt),r]
  refine ⟨U,d,hu,nn,total,alt,?_,?_,?_⟩
  · let y := Purity16.read (shrink (load x))
    have hy : load y = shrink (load x) := load_read _ (shrink_grade (load_grade _))
    rw [← move_shrink U hu block x y hy,load_norm,Cut16.norm_preserved U hu y,← load_norm,hy]
  · apply transported_diff U hu _ _ _ _ (shrink_grade (load_grade _))
      (shrink_grade (load_grade _)) (square_grade w z) (square_grade (weighted d) z) _ (rot z)
    let y := Purity16.read (shrink (load x))
    have hy : load y = shrink (load x) := load_read _ (shrink_grade (load_grade _))
    rw [← move_shrink U hu block x y hy,Cut16.transform,hy]
  · simpa only [one_smul] using transported_norm U hu _ _ (square_grade w 1)
      (square_grade (weighted d) 1) (rot 1)

theorem nearModel (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    {D : ℝ} (pos : 0 ≤ D) (small : D ≤ 1/100000)
    (e : error (load x)+0.8*(mass first (load x) 0-1/2)^2 ≤ 9.82*D)
    (nn : 0.546 ≤ ‖shrink (load x)‖^2) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load (Cut16.move U x))‖^2 = ‖shrink (load x)‖^2 ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 216*D := by
  let y := shrink (load x)
  let w := mask y
  let t := mass first (load x) 0-1/2
  have en : ‖y‖^2 = 5/9-8/9*t := by unfold y t;rw [shrink_norm,load_norm,n];ring
  have u : 9.82 ≤ 17.68*‖y‖^2 + 80000*t^2 := by
    rw [en]
    linarith only [sq_nonneg (t-17.68*4/(9*80000))]
  have e1 : error (load x) ≤ 17.68*D*‖y‖^2 := by
    change error _ + 0.8*t^2 ≤ _ at e
    linarith only [e,mul_le_mul_of_nonneg_right u pos,mul_le_mul_of_nonneg_right small (sq_nonneg t)]
  have gp : 0 < ‖y‖^2 := lt_of_lt_of_le (by norm_num) nn
  have cap : 22/3*error (load x) ≤ 0.00239*(‖y‖^2)^2 := by
    change 0.546 ≤ ‖y‖^2 at nn
    linarith only [e1,mul_le_mul_of_nonneg_right small gp.le,mul_le_mul_of_nonneg_right nn gp.le,gp]
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,keep,et,en'⟩ := nearTransport x w hw (mask_cross _) c
  have ub : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ 0.00239*(∑ i, d i^2)^2 := by
    rw [sw,weightedSquare,en']
    exact square_charge x cap gp
  obtain ⟨r,dist⟩ := flat_distance_small (shrink (load (Cut16.move U x))) d hd nd c 0.902 0.00239
    (by norm_num) (by norm_num) (by norm_num) ub
  rw [sw,et,en'] at dist
  refine ⟨U,r,hu,keep,?_⟩
  apply le_of_mul_le_mul_left _ gp
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  linarith only [mul_le_mul_of_nonneg_left dist gp.le,h,e1,mul_nonneg pos gp.le]

theorem nearObtain (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/100000) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       (mass first (load (Cut16.move U x)) 0-1/2)^2 ≤ 8*distanceSq x ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ 216*distanceSq x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have dist : distanceSq x = 8/9*(8/3-FourCut.occupation (load y)) := by
    unfold y;rw [v.1,l]
  have ch : 31/27 ≤ CPair.wt (CPair.coeff (load y)) := by
    unfold y;linarith only [Attack91.score x n p,q,w]
  obtain ⟨e,nn⟩ := nearFrame _ hx ny (by rw [tr,p];norm_num) hi dist ch small
  have nn' := (Cut16.norm_preserved R hr x).trans n
  obtain ⟨U,r,hu,keep,h⟩ := nearModel y nn' (by linarith only [hi,dist]) small e nn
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
#check Connect.nearTransport
#print axioms Connect.nearTransport
#check Connect.nearModel
#print axioms Connect.nearModel
#check Connect.nearObtain
#print axioms Connect.nearObtain
