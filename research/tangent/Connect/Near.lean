import Connect.NearMedium
import Connect.NearPhase
import Connect.NearBlocks

/- The two ranges use different estimates for the shrunk approximation.
Both use the extra orbital phase and the signed common Bessel bound. -/
noncomputable section
namespace Connect
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91 DeletionFock16 CPair Better
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem nearOriented (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (c : ℂ)
    {p D R C H : ℝ} (p0 : 0 ≤ p) (pos : 0 ≤ D)
    (f : ⟪load starState,load x⟫_ℂ = (p:ℂ))
    (top : (mass first (load x) 0-1/2)^2 ≤ 8*D)
    (err : ‖shrink (load x)-c • shrink (load starState)‖^2 ≤ R*D)
    (range : 5*R*D ≤ 0.18) (squared : 25*R^2*D ≤ H)
    (budget : (5*R-2.4*R)+0.28*H+1.92*(2*(8+H/4)*100/324) ≤ C) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ C*D := by
  let g := bladeTerm x 0
  let u := linearBlock x
  let v := squareBlock x
  have b := threeBessel x n
  obtain ⟨t,nt,inc⟩ := phaseGain g u v b
  have total : g+u+v = (p:ℂ) := (totalOverlap x).symm.trans f
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < 2 by decide)
  have nz : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (show 2 ≠ 0 by decide)).mp
    rw [← norm_pow,hz,nt,one_pow]
  let V := lowerMatrix z
  have hv := lowerUnitary z nz
  obtain ⟨U,hu,h⟩ := align (Cut16.move V x) ((Cut16.norm_preserved V hv x).trans n)
  refine ⟨comp U V,comp_unitary _ _ hu hv,?_⟩
  rw [move_comp,h]
  apply nearScalar (x:=g.re-p/2) (y:=g.im) (z:=v.im+g.im/3) p0 pos _ _ _ _ range squared budget
  · have su : u = (p:ℂ)-g-v := by linear_combination total
    change 2*‖g‖^2+3*‖u‖^2+6*‖v‖^2 ≤ 1 at b
    rw [su] at b
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im] at b
    linarith only [b,sq_nonneg (v.re+g.re/3-p/3)]
  · have h0 := shrinkResidual x n c f
    unfold g
    linarith only [h0,err]
  · have top0 : mass first (load x) 0 = 2*(g.re^2+g.im^2) := by
      have m := cycle_mass x
      change ‖g‖^2 = _ at m
      rw [Complex.sq_norm,Complex.normSq_apply] at m
      linarith only [m]
    rw [top0] at top
    simpa only [sub_add_cancel] using top
  · rw [total,Complex.ofReal_re] at inc
    rw [Better.overlap,show V = lowerMatrix z from rfl,cycle_overlap,hz]
    change 2*(1-‖g+t*u+t^2*v‖) ≤ _
    linarith only [inc]

theorem nearLift (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    {D R C H : ℝ} (pos : 0 ≤ D)
    (model : ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       (mass first (load (Cut16.move U x)) 0-1/2)^2 ≤ 8*D ∧
       ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤ R*D)
    (range : 5*R*D ≤ 0.18) (squared : 25*R^2*D ≤ H)
    (budget : (5*R-2.4*R)+0.28*H+1.92*(2*(8+H/4)*100/324) ≤ C) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ C*D := by
  obtain ⟨V,r,hv,top,err⟩ := model
  let y := Cut16.move V x
  let t := ⟪load starState,load y⟫_ℂ
  obtain ⟨a,ha,e⟩ := best_phase t
  obtain ⟨A,hA,hrot⟩ := move_phase y a ha
  let z := Cut16.move A y
  have eq : load z = a • load y := by unfold z;rw [hrot,load_smul]
  have f : ⟪load starState,load z⟫_ℂ = (‖t‖:ℂ) := by rw [eq,inner_smul_right];exact e
  have nz : ∑ i, ‖z i‖^2 = 1 := (Cut16.norm_preserved A hA y).trans ((Cut16.norm_preserved V hv x).trans n)
  have pm : mass first (load z) 0 = mass first (load y) 0 := by
    have e₁ : ‖shrink (load z)‖^2 = ‖shrink (load y)‖^2 := by rw [eq,shrink_smul,norm_smul,ha,one_mul]
    rw [shrink_norm,shrink_norm,load_norm,nz,load_norm,show ∑ i, ‖y i‖^2 = 1 from
      (Cut16.norm_preserved V hv x).trans n] at e₁
    linarith only [e₁]
  let k := (Real.sqrt (1/18) : ℂ)
  have kn : k ≠ 0 := by
    unfold k
    exact_mod_cast (show Real.sqrt (1/18) ≠ 0 by positivity)
  have rep : (r/k) • shrink (load starState) = YangOrbit.representative r := by
    rw [star_shrink]
    ext s : 1
    change r/k * (if s ∈ YangOrbit.blades then k else 0) =
      (if s ∈ YangOrbit.blades then r else 0)
    split
    · exact div_mul_cancel₀ _ kn
    · rw [mul_zero]
  have ez : ‖shrink (load z)-(a*(r/k)) • shrink (load starState)‖^2 ≤ R*D := by
    rw [eq,shrink_smul,← smul_smul,rep,← smul_sub,norm_smul,ha,one_mul]
    exact err
  obtain ⟨U,hu,d⟩ := nearOriented z nz _ (norm_nonneg _) pos f (by rw [pm];exact top) ez range squared budget
  refine ⟨comp U (comp A V),comp_unitary _ _ hu (comp_unitary _ _ hA hv),?_⟩
  rw [move_comp,move_comp]
  exact d

theorem nearChallenge (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/100000) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 600*distanceSq x :=
  nearLift x n (H:=12) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (nearObtain x n p q small)
    (by linarith only [small]) (by linarith only [small]) (by norm_num)

theorem mediumChallenge (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (small : distanceSq x ≤ 1/11500) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 1300*distanceSq x :=
  nearLift x n (H:=350) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mediumObtain x n p q small)
    (by linarith only [small]) (by linarith only [small]) (by norm_num)

end Connect
#check Connect.nearOriented
#print axioms Connect.nearOriented
#check Connect.nearLift
#print axioms Connect.nearLift
#check Connect.nearChallenge
#print axioms Connect.nearChallenge
#check Connect.mediumChallenge
#print axioms Connect.mediumChallenge
