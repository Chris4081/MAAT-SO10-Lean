import Seven.GramMass
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset
open YangOrbit (signI)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

theorem witnessMake :
    CPair.make (CPair.polar adversary) adversary =
      (-13/72:ℂ) • put 0 (put 1 adversary) + (13/72:ℂ) • put 2 (put 3 adversary) := by
  simp only [CPair.make,CPair.ups,map_sum,map_smul,CPair.polar,edgeCoeff]
  simp (config := {decide := true}) [Fin.sum_univ_succ]
  simp only [map_ofNat]
  rw [Purity16.pc 1 0,Purity16.pc 3 2]
  module

theorem leftArmZero (i : Orb) : put i (put 0 (put 1 adversary)) patch = 0 := by
  have off : ∀ l : Orb, ∀ k, arms k ≠ ((patch.erase l).erase 0).erase 1 := by decide +kernel
  simp [put_at,armOther _ (off i)]

theorem rightArmZero (i : Orb) (ne : i ≠ 0) : put i (put 2 (put 3 adversary)) patch = 0 := by
  have off : ∀ l : Orb, l ≠ 0 → ∀ k, arms k ≠ ((patch.erase l).erase 2).erase 3 := by decide +kernel
  simp [put_at,armOther _ (off i ne)]

theorem rightArmOne : put 0 (put 2 (put 3 adversary)) patch = amplitude 1 := by
  have sgI (u : Orb) (s : Finset Orb) : sg u s = (signI u s : ℂ) := by simp [sg,signI]
  rw [put_at,put_at,put_at,
    if_pos (by decide : (0:Orb) ∈ patch),
    if_pos (by decide : (2:Orb) ∈ patch.erase 0),
    if_pos (by decide : (3:Orb) ∈ (patch.erase 0).erase 2),
    show ((patch.erase 0).erase 2).erase 3 = arms 1 by decide,armValue,sgI,sgI,sgI,
    show signI 0 patch = 1 by decide,show signI 2 (patch.erase 0) = -1 by decide,
    show signI 3 ((patch.erase 0).erase 2) = -1 by decide]
  simp

def firstWeight : ℝ := 13/72 * Real.sqrt (13/144)

theorem exactDirection :
    dualRow witness patch = (firstWeight:ℂ) • DeletionFock16.axis 0 := by
  ext i : 1
  simp only [dualRow,PiLp.toLp_apply,loadWitness,witnessMake,map_add,map_smul,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,leftArmZero,mul_zero,zero_add]
  by_cases ne : i=0
  · subst i
    rw [rightArmOne]
    simp (config := {decide := true}) [amplitude,firstWeight,DeletionFock16.axis]
    simp only [map_ofNat]
  simp [rightArmZero i ne,DeletionFock16.axis,EuclideanSpace.single_apply,ne]

theorem exactProduct :
    ‖⟪dualRow witness patch,DeletionFock16.axis 0⟫_ℂ‖^2 =
      pairReserve witness patch (DeletionFock16.axis 0) *
        fourReserve witness patch (DeletionFock16.axis 0) := by
  have u : ‖DeletionFock16.axis (0:Orb)‖ = 1 := by simp [DeletionFock16.axis]
  rw [exactDirection,inner_smul_left,inner_self_eq_norm_sq_to_K,u,Complex.conj_ofReal,patchFailure.2]
  have e : ‖(firstWeight:ℂ)‖^2 = 2197/746496 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,firstWeight,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [RCLike.ofReal_one,one_pow,mul_one] using e

theorem witnessQ : 972*P₂ witness = 5737/96 := by
  have h := missing_total witness
  simp only [missing,loadWitness,edgeCoeff] at h
  simp (config := {decide := true}) [Fin.sum_univ_succ] at h
  norm_num at h
  unfold W at h
  linarith only [h,Attack91.score witness witnessNorm witnessPurity]

/-- The naive additive bound is false even on the normalized, actual
    dual direction of a pure state at the target one-particle purity.
    The product inequality is attained in that direction. -/
theorem tensorAdditiveFalse :
    ∃ (ψ : State) (S : Finset Orb) (v : V Orb) (r : ℝ),
      Alternating ψ ∧ normalized ψ ∧ p₁ ψ = 7/54 ∧ 972*p₂ ψ = 5737/96 ∧
      Diag (compress ψ) ∧ S.card = 7 ∧ ‖v‖ = 1 ∧ (∀ i, i ∉ S → v i = 0) ∧
      0 < r ∧ dualRow (compress ψ) S = (r:ℂ) • v ∧
      additiveCandidate (compress ψ) S v = -1859/124416 ∧
      ‖⟪dualRow (compress ψ) S,v⟫_ℂ‖^2 = 2197/746496 ∧
      pairReserve (compress ψ) S v * fourReserve (compress ψ) S v = 2197/746496 := by
  refine ⟨tensor (load witness),patch,DeletionFock16.axis 0,firstWeight,tensor_alt _,
    (tensor_norm _ (load_grade _)).trans ((load_norm _).trans witnessNorm),
    witnessPurity,witnessQ,?_⟩
  rw [compress_tensor]
  refine ⟨witnessDiag,by decide +kernel,by simp [DeletionFock16.axis],?_,
    by unfold firstWeight;positivity,exactDirection,patchFailure.1,
    exactProduct.trans patchFailure.2,patchFailure.2⟩
  intro i hi
  have ne : i ≠ 0 := fun h => hi (h.symm ▸ (by decide : (0:Orb) ∈ patch))
  simp [DeletionFock16.axis,EuclideanSpace.single_apply,ne]

end Seven
#check Seven.witnessMake
#print axioms Seven.witnessMake
#check Seven.leftArmZero
#print axioms Seven.leftArmZero
#check Seven.rightArmZero
#print axioms Seven.rightArmZero
#check Seven.rightArmOne
#print axioms Seven.rightArmOne
#check Seven.exactDirection
#print axioms Seven.exactDirection
#check Seven.exactProduct
#print axioms Seven.exactProduct
#check Seven.witnessQ
#print axioms Seven.witnessQ
#check Seven.tensorAdditiveFalse
#print axioms Seven.tensorAdditiveFalse
