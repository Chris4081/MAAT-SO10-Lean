import Orbit89.Scalar
import Orbit89.Canonical
import Orbit89.Cost
import EndpointAudit

/- Characterize the orbit without quotienting by an unspecified global phase. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 PairLift
set_option maxHeartbeats 4800000
set_option maxRecDepth 9000

def starState : Paper16.Input :=
  lift (EndpointAudit.vec 3 (Real.sqrt (1/18)))

def Hits (x : Paper16.Input) : Prop :=
  ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = starState

theorem star_data : EndpointAudit.fixed starState ∧ 972*Paper16.P₂ starState = 89 := by
  obtain ⟨f,q⟩ := EndpointAudit.signed 3 (Real.sqrt (1/18)) (by norm_num)
    (Real.sq_sqrt (by norm_num))
  exact ⟨f,q.trans (by norm_num)⟩

theorem star_occ : FourCut.occupation (load starState) = 8/3 := by
  obtain ⟨n,_,_,_,_,z⟩ := star_data.1
  have q := FourCut.spent (load starState)
  rw [load_norm,n,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2] at q
  linarith only [q]

theorem star_shrink : shrink (load starState) =
    YangOrbit.representative (Real.sqrt (1/18) : ℂ) := by
  have mem : ∀ i, blade i ∈ YangOrbit.blades := by decide +kernel
  have spread : Finset.univ.image blade = YangOrbit.blades := by decide +kernel
  unfold starState
  rw [loaded]
  ext s : 1
  rw [shrink_apply]
  by_cases hs : s ∈ YangOrbit.blades
  · rw [← spread] at hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    have ms : miss first (blade i) = 0 ↔ i = 0 := by fin_cases i <;> decide
    simp only [at_blade,ms]
    have same : YangOrbit.representative (Real.sqrt (1/18) : ℂ) (blade i) =
        (Real.sqrt (1/18) : ℂ) := if_pos (mem i)
    rw [same]
    fin_cases i <;> norm_num [EndpointAudit.vec]
  · have ne : ∀ i, blade i ≠ s := fun i e => hs (e ▸ mem i)
    rw [outside _ _ ne]
    change _ = if s ∈ YangOrbit.blades then _ else _
    rw [if_neg hs];simp

theorem shrink_injective : Function.Injective shrink := by
  intro x y he
  ext s : 1
  have h := congrArg (fun z : Space => z s) he
  dsimp only at h
  rw [shrink_apply,shrink_apply] at h
  split at h
  · exact (div_left_inj' (by norm_num : (3:ℂ) ≠ 0)).mp h
  · exact h

theorem shrink_smul (x : Space) (c : ℂ) : shrink (c • x) = c • shrink x := by
  ext s : 1
  rw [shrink_apply,PiLp.smul_apply,PiLp.smul_apply,shrink_apply]
  split <;> simp [mul_div_assoc]

theorem unscale (x : Paper16.Input) (a : ℂ) (ha : ‖a‖^2 = 1/10)
    (eq : renorm (load x) = YangOrbit.representative a) : Hits x := by
  let k := (Real.sqrt (9/5) : ℂ) * (Real.sqrt (1/18) : ℂ)
  have k2 : ‖k‖^2 = 1/10 := by
    simp only [k,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/5),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/18)]
    norm_num
  have kn : k ≠ 0 := by intro h; rw [h] at k2;norm_num at k2
  have ca : ‖a/k‖ = 1 := by
    have b : ‖a‖ = ‖k‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
      (ha.trans k2.symm)
    rw [norm_div,b,div_self (norm_ne_zero_iff.mpr kn)]
  apply scalar_phase x starState (a/k) ca
  apply shrink_injective
  rw [shrink_smul,star_shrink]
  have nn : (Real.sqrt (9/5) : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (9/5) ≠ 0 by positivity)
  apply (smul_right_injective Space nn)
  change renorm (load x) = _
  rw [eq]
  ext s : 1
  change (if s ∈ YangOrbit.blades then a else 0) = (Real.sqrt (9/5) : ℂ) * (a/k *
    (if s ∈ YangOrbit.blades then (Real.sqrt (1/18) : ℂ) else 0))
  split
  · calc
      _ = a / k * k := (div_mul_cancel₀ _ kn).symm
      _ = _ := by unfold k; ring
  · ring

theorem classified_frame (x : Paper16.Input) (n : ∑ i, ‖x i‖^2 = 1)
    (p : Dual89.profile (load x)) : Hits x := by
  let z := Purity16.read (shrink (load x))
  have hz : load z = shrink (load x) := load_read _ (shrink_grade (load_grade _))
  let y : Paper16.Input := (Real.sqrt (9/5) : ℂ) • z
  have hy : load y = renorm (load x) := by unfold y; rw [load_smul,hz]; rfl
  have nx := (load_norm x).trans n
  have ny := (load_norm y).symm.trans ((congrArg (fun t : Space => ‖t‖^2) hy).trans (renorm_norm nx p))
  have eq := extremal (load x) (load_grade x) nx p (shrink_cost _ (load_grade x) p)
  have zero := polar_zero p.2.2.2.2.2.2.1 (shrink_coeff (load x))
  rw [←hy] at eq zero
  obtain ⟨U,a0,hu,b,a1,a2⟩ := canonical y ny eq zero
  have std : renorm (load (Cut16.move U x)) = YangOrbit.representative a0 := by
    have h := a2
    unfold y at h
    rw [move_smul,move_shrink U hu b x z hz] at h
    exact h
  obtain ⟨V,hv,v⟩ := unscale _ _ a1 std
  exact ⟨comp V U,comp_unitary _ _ hv hu,by rw [move_comp,v]⟩

theorem to_star (x : Paper16.Input) (n : ∑ i, ‖x i‖^2 = 1) (p : Paper16.P₁ x = 7/54)
    (l : Attack91.L₄ x = 8/3) (q : 972*Paper16.P₂ x = 89) : Hits x := by
  obtain ⟨U,hu,_,_,profile⟩ := Dual89.equality_case x n p l q
  obtain ⟨V,hv,v⟩ := classified_frame _ ((Cut16.norm_preserved U hu x).trans n) profile
  exact ⟨comp V U,comp_unitary _ _ hv hu,by rw [move_comp,v]⟩

end Orbit89
#check Orbit89.star_data
#print axioms Orbit89.star_data
#check Orbit89.star_occ
#print axioms Orbit89.star_occ
#check Orbit89.star_shrink
#print axioms Orbit89.star_shrink
#check Orbit89.shrink_injective
#print axioms Orbit89.shrink_injective
#check Orbit89.shrink_smul
#print axioms Orbit89.shrink_smul
#check Orbit89.unscale
#print axioms Orbit89.unscale
#check Orbit89.classified_frame
#print axioms Orbit89.classified_frame
#check Orbit89.to_star
#print axioms Orbit89.to_star
