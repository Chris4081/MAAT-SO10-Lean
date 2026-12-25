import Seven.GramEdges
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset

set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

theorem armPatch : ∀ i, arms i ⊆ patch ↔ i = 0 ∨ i = 1 := by decide +kernel

theorem patchValue (i : Fin 6) :
    ‖Ten.mask patch adversary (arms i)‖^2 =
      if i = 0 ∨ i = 1 then (if i=0 then (79:ℝ)/144 else 13/144) else 0 := by
  by_cases a : arms i ⊆ patch
  · rw [if_pos ((armPatch i).mp a)]
    simpa only [Ten.mask,PiLp.toLp_apply,if_pos a] using armMass i
  rw [if_neg (mt (armPatch i).mpr a)]
  simp [Ten.mask,a]

theorem patchNorm : ‖Ten.mask patch (load witness)‖^2 = 92/144 := by
  rw [loadWitness,EuclideanSpace.norm_sq_eq,armSum _ (by intro A h; simp [Ten.mask,h])]
  simp_rw [patchValue]
  simp (config := {decide := true}) [Fin.sum_univ_succ]
  norm_num

theorem patchLower : ‖lower (DeletionFock16.axis 0) (Ten.mask patch (load witness))‖^2 = 79/144 := by
  have act : lower (DeletionFock16.axis (0:Orb)) = take 0 := by
    ext x : 1
    simp [lower,DeletionFock16.axis,EuclideanSpace.single_apply,ite_smul]
  rw [act,loadWitness]
  change CPair.occ _ 0 = _
  rw [CPair.occ_sum,armSum _ (by intro A h; simp [Ten.mask,h])]
  simp_rw [patchValue]
  simp (config := {decide := true}) [Fin.sum_univ_succ,arms]

theorem patchPair : pairMass witness patch = 2*(13/72)^2 := by
  rw [pairMassFormula]
  simp only [missing,loadWitness,edgeCoeff]
  simp (config := {decide := true}) [patch,sum_insert]
  norm_num

theorem patchHit :
    ‖hitPair (DeletionFock16.axis 0) (maskedForm witness (insidePairs patch))‖^2 = (13/72)^2 := by
  have eq (j : Orb) :
      hitPair (DeletionFock16.axis 0) (maskedForm witness (insidePairs patch)) j =
        if j=1 then (-13/72:ℂ) else 0 := by
    simp [hitPair,DeletionFock16.axis,EuclideanSpace.single_apply,ite_mul]
    simp only [maskedForm,insidePairs,PiLp.toLp_apply,mem_filter,mem_univ,true_and,
      loadWitness,edgeCoeff]
    by_cases h : j=1
    · subst j
      simp (config := {decide := true})
    simp (config := {decide := true}) [h]
  rw [EuclideanSpace.norm_sq_eq,sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [eq,if_pos rfl,norm_div,norm_neg]
    norm_num
  intro j _ h
  simp [eq,h]

def additiveCandidate (x : Input) (S : Finset Orb) (v : V Orb) :=
  pairReserve x S v * ‖Ten.mask S (load x)‖^2 -
      pairMass x S * ‖lower v (Ten.mask S (load x))‖^2

theorem patchFailure :
    additiveCandidate witness patch (DeletionFock16.axis 0) = -1859/124416 ∧
    pairReserve witness patch (DeletionFock16.axis 0) * fourReserve witness patch (DeletionFock16.axis 0) = 2197/746496 := by
  have u : ‖DeletionFock16.axis (0:Orb)‖ = 1 := by simp [DeletionFock16.axis]
  unfold additiveCandidate pairReserve fourReserve
  rw [u,patchHit,patchPair,patchNorm,patchLower]
  norm_num

theorem additiveFalse :
    ∃ (x : Input) (S : Finset Orb) (v : V Orb),
      N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ S.card = 7 ∧ ‖v‖ = 1 ∧
      (∀ i, i ∉ S → v i = 0) ∧
      additiveCandidate x S v < ‖⟪dualRow x S,v⟫_ℂ‖^2 := by
  refine ⟨witness,patch,DeletionFock16.axis 0,witnessNorm,witnessPurity,witnessDiag,by decide +kernel,
    by simp [DeletionFock16.axis],?_,?_⟩
  · intro i hi
    have ne : i ≠ 0 := fun h => hi (h.symm ▸ (by decide : (0:Orb) ∈ patch))
    simp [DeletionFock16.axis,EuclideanSpace.single_apply,ne]
  rw [patchFailure.1]
  exact lt_of_lt_of_le (by norm_num : (-1859:ℝ)/124416 < 0) (sq_nonneg _)

end Seven
#check Seven.armPatch
#print axioms Seven.armPatch
#check Seven.patchValue
#print axioms Seven.patchValue
#check Seven.patchNorm
#print axioms Seven.patchNorm
#check Seven.patchLower
#print axioms Seven.patchLower
#check Seven.patchPair
#print axioms Seven.patchPair
#check Seven.patchHit
#print axioms Seven.patchHit
#check Seven.patchFailure
#print axioms Seven.patchFailure
#check Seven.additiveFalse
#print axioms Seven.additiveFalse
