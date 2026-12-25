import Seven.ExactPolar
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

theorem normShift (a : ℂ) (ha : ‖a‖^2 = 9) (c : ℝ) :
    ‖a+(c:ℂ)‖^2 = 9+2*c*a.re+c^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
     Complex.ofReal_re,Complex.ofReal_im] at ha ⊢
  linarith only [ha]

theorem killMass88 (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) (j : Fin 5) :
    ‖CPair.kill (CPair.polar (phSpace a b)) (phSpace a b) (smallArm j)‖^2 =
    if j<2 then 144*(10+2*a.re)/5832 else 16*(34+10*a.re)/5832 := by
  have one : ‖a+1‖^2 = 10+2*a.re := by
    have d := normShift a ha 1
    rw [Complex.ofReal_one] at d
    linarith only [d]
  have five : ‖a+5‖^2 = 34+10*a.re := by
    have d := normShift a ha 5
    rw [Complex.ofReal_ofNat] at d
    linarith only [d]
  have cube : ‖(b:ℂ)^3‖^2 = 1/5832 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,←pow_mul,show 3*2 = 2*3 by decide,
      pow_mul,sq_abs,hb]
    norm_num
  rw [killAt]
  split
  · rw [norm_mul,norm_mul,mul_pow,mul_pow,cube,one,norm_neg]
    norm_num
    ring
  rw [norm_mul,norm_mul,mul_pow,mul_pow,cube,five,norm_neg]
  norm_num
  ring

theorem killExact (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    Ten.K (phState a b) = (4512+1056*a.re)/5832 := by
  have inj : Function.Injective smallArm := by
    have e : ∀ i j, smallArm i = smallArm j → i=j := by decide +kernel
    exact fun _ _ h => e _ _ h
  have zero (S : Finset Orb) (_ : S ∈ univ) (hs : S ∉ univ.image smallArm) :
      ‖CPair.kill (CPair.polar (phSpace a b)) (phSpace a b) S‖^2 = 0 := by
    have out : ∀ j, smallArm j ≠ S := fun j e => hs (mem_image.mpr ⟨j,mem_univ _,e⟩)
    rw [sparseKill,eval_sum]
    simp [takeOther a b _ S out]
  rw [Ten.K,phLoaded,EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ (univ.image smallArm)) zero,
    sum_image inj.injOn]
  simp_rw [killMass88 a b ha hb]
  simp (config := {decide := true}) [Fin.sum_univ_succ]
  ring

theorem phaseVar88 (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    Var (phState a b) = 320/729 := by
  rw [←weighted_h _ (phData _ _ ha hb).1 (phDiag _ _ ha hb)]
  simp only [phT _ _ ha hb,phH _ _ ha hb]
  simp (config := {decide := true}) [Fin.sum_univ_succ,PairLift.block]
  norm_num

set_option maxHeartbeats 15000000

theorem residualExact (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18)
    (m : ℝ) :
    residualSq (phState a b) m =
      8*(1-a.re/3)*(4*a.re+13)/405 + (m-1+(3-a.re)/10)^2*(320/729) := by
  obtain ⟨n,p⟩ := phData a b ha hb
  have dg := phDiag a b ha hb
  have cost := budget _ n dg _ (phEqns a b ha hb)
  have up : ‖gradient6 (phState a b)‖^2 = W (phState a b) - price (phState a b) +
    Ten.K (phState a b) := carIdentity _ n p dg
  rw [residual_formula _ n dg,up,loadPrice,killExact a b ha hb,phaseVar88 a b ha hb]
  rw [phaseVar88 a b ha hb] at cost
  rw [show price (phState a b) =
      2 * mu (27/10*(1-a.re/3)) * (320/729) - 4/27 * W (phState a b) by linarith only [cost],
    phW a b hb,phNorm _ ha,mu]
  ring

theorem phaseRowsExact (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18)
    (m : ℝ) (U : Matrix10) (hu : Unitary16.Unitary U)
    (d : Diag (Cut16.move U (phState a b))) :
    ∑ A ∈ triples, loss (Cut16.move U (phState a b)) m A =
      32*(1-a.re/3)*(4*a.re+13)/405 + (m-1+(3-a.re)/10)^2*(1280/729) := by
  obtain ⟨n,p⟩ := phData a b ha hb
  rw [invariant _ n p (phDiag a b ha hb) m U hu d,total_loss,residualExact a b ha hb]
  ring

theorem phaseScoreExact (q : ℝ) (lo : 65 < q) (hi : q < 89) :
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ 972*P₂ x = q ∧
      Eqns x (9/40*(89-q)) ∧ (∀ k, ¬Slope x k) ∧
      ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U x) → ∀ m : ℝ,
      ∑ A ∈ triples, loss (Cut16.move U x) m A =
        8*(89-q)*(q-64)/1215 + (m-1+(89-q)/40)^2*(1280/729) := by
  let u := (q-77)/4
  let a : ℂ := ⟨u,Real.sqrt (9-u^2)⟩
  let b := Real.sqrt (1/18)
  have f : 0 < 9-u^2 := by
    unfold u;linarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have im : a.im^2 = 9-u^2 := Real.sq_sqrt f.le
  have ha : ‖a‖^2 = 9 := by
    rw [Complex.sq_norm,Complex.normSq_apply,←sq a.im,im,show a.re = u from rfl]; ring
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  obtain ⟨n,p⟩ := phData a b ha hb
  refine ⟨phState a b,n,p,phDiag _ _ ha hb,?_,?_,phNoSlope _ _ ha hb
    ((Real.sqrt_pos.mpr f).ne'),?_⟩
  · rw [phScore a b ha hb,show a.re = (q-77)/4 from rfl];ring
  · rw [show 9/40*(89-q) = 27/10*(1-a.re/3) by rw [show a.re = (q-77)/4 from rfl];ring]
    exact phEqns a b ha hb
  intro U hu d m
  rw [phaseRowsExact a b ha hb m U hu d,show a.re = (q-77)/4 from rfl]
  ring

end Seven
#check Seven.normShift
#print axioms Seven.normShift
#check Seven.killMass88
#print axioms Seven.killMass88
#check Seven.killExact
#print axioms Seven.killExact
#check Seven.phaseVar88
#print axioms Seven.phaseVar88
#check Seven.residualExact
#print axioms Seven.residualExact
#check Seven.phaseRowsExact
#print axioms Seven.phaseRowsExact
#check Seven.phaseScoreExact
#print axioms Seven.phaseScoreExact
