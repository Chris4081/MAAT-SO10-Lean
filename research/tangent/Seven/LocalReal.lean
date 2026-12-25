import Seven.Endpoint
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open DeletionFock16 (phase)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

theorem realArm (b : ℝ) (A : Finset Orb) :
    conj (phSpace (-3) b A) = phSpace (-3) b A := by
  by_cases out : ∀ i, PairLift.blade i ≠ A
  · simp [phOutside _ _ A out]
  push Not at out
  obtain ⟨i,rfl⟩ := out
  rw [phAt]
  fin_cases i <;> simp [phVec,map_ofNat]

theorem realCoef (b : ℝ) (i j : Orb) :
    conj (CPair.polar (phSpace (-3) b) i j) = CPair.polar (phSpace (-3) b) i j := by
  rw [CPair.polar,singleEdge88,pairWeight88]
  split_ifs <;> simp [map_ofNat]

theorem realBlade (b : ℝ) (j : Fin 210) :
    (bladeContraction (phState (-3) b) j).im = 0 := by
  have realPhase (A : Finset Orb) : conj (phase A) = phase A := by
    simp [phase,sg_conj]
  have mapif (p : Prop) [Decidable p] (x y : ℂ) : conj (if p then x else y) =
      (if p then conj x else conj y) := by split <;> rfl
  have z : conj (bladeContraction (phState (-3) b) j) = bladeContraction (phState (-3) b) j := by
    rw [← hodge_entry,gradient6,phLoaded]
    simp only [CPair.make,CPair.ups,map_sum,map_smul,eval_sum,PiLp.smul_apply,smul_eq_mul,
      put_at,map_mul,map_inv₀,map_ofNat,realPhase,realCoef,mapif,map_zero,realArm,sg_conj]
  have im := congrArg Complex.im z
  rw [Complex.conj_im] at im
  linarith only [im]

theorem realOutside (a : ℂ) (b : ℝ) (B : Finset Orb)
    (out : ∀ i : Fin 10, PairLift.blade i ≠ B) (i : Orb) :
    put i (put (phMate i) (phSpace a b)) Bᶜ = 0 := by
  have prop : ∀ i m, i ∉ PairLift.blade m → phMate i ∉ PairLift.blade m →
      ∃ k, PairLift.blade k = (insert i (insert (phMate i) (PairLift.blade m)))ᶜ :=
    by decide +kernel
  rw [put_at,put_at]
  by_cases f : i ∈ Bᶜ
  · by_cases g : phMate i ∈ Bᶜ.erase i
    · have off : ∀ m, PairLift.blade m ≠ (Bᶜ.erase i).erase (phMate i) := by
        intro m r
        have u : i ∉ PairLift.blade m := by rw [r];simp
        have v : phMate i ∉ PairLift.blade m := by rw [r];simp
        obtain ⟨k,e⟩ := prop i m u v
        rw [r,Finset.insert_erase g,Finset.insert_erase f,compl_compl] at e
        exact out k e
      rw [phOutside a b _ off]
      simp
    rw [if_pos f,if_neg g,mul_zero]
  rw [if_neg f]

theorem outsideBlade (a : ℂ) (b : ℝ) (j : Fin 210)
    (out : ∀ i : Fin 10, PairLift.blade i ≠ (numbering j).val) :
    bladeContraction (phState a b) j = 0 := by
  rw [← hodge_entry,gradient6,phLoaded]
  simp only [CPair.make,CPair.ups,map_sum,map_smul,eval_sum,PiLp.smul_apply,smul_eq_mul]
  have term (i l : Orb) :
      CPair.polar (phSpace a b) i l * put i (put l (phSpace a b)) (numbering j).valᶜ = 0 := by
    by_cases h : l = phMate i
    · subst l
      rw [realOutside a b _ out i,mul_zero]
    rw [CPair.polar,singleEdge88,if_neg h,map_zero,zero_mul]
  simp only [term,Finset.sum_const_zero,mul_zero]

theorem realSupport (b : ℝ) (j : Fin 210) :
    (bladeContraction (phState (-3) b) j).im = 0 ∧
      ((∀ i : Fin 10, PairLift.blade i ≠ (numbering j).val) →
        bladeContraction (phState (-3) b) j = 0) :=
  ⟨realBlade b j,outsideBlade (-3) b j⟩

end Seven
#check Seven.realArm
#print axioms Seven.realArm
#check Seven.realCoef
#print axioms Seven.realCoef
#check Seven.realBlade
#print axioms Seven.realBlade
#check Seven.realOutside
#print axioms Seven.realOutside
#check Seven.outsideBlade
#print axioms Seven.outsideBlade
#check Seven.realSupport
#print axioms Seven.realSupport
