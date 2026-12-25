import TPolar
import TIndex

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

theorem raw_basis : rawStar = PairLift.lift (EndpointAudit.vec 3 1) := by
  have rt : Real.sqrt 18 * Real.sqrt (1/18) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 18)]
    norm_num
  have a (k : Fin 10) :
      Real.sqrt 18 * (EndpointAudit.vec 3 (Real.sqrt (1/18)) k) = EndpointAudit.vec 3 1 k := by
    generalize Real.sqrt (1/18) = z at rt ⊢
    fin_cases k <;> norm_num [EndpointAudit.vec] <;> linarith only [rt]
  funext i
  have alat (v : PairBox.PairAmp) : PairLift.lift v i =
      ∑ j, if PairLift.blade j = (numbering i).val then (v j : ℂ) else 0 := rfl
  simp only [rawStar,starState,Pi.smul_apply,smul_eq_mul,alat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · exact_mod_cast a k
  · exact mul_zero _

theorem raw_gen (A : Matrix10) (k : Fin 210) :
    generator A rawStar k = Real.sqrt 18 • generator A starState k := by
  have e (s : Finset Orb) : load rawStar s = (↑(Real.sqrt 18) : ℂ)*load starState s := by
    have aux (v : Input) : load v s =
        if hs : s.card = 4 then v (numbering.symm ⟨s,hs⟩) else 0 := rfl
    rw [aux,aux]
    split
    · rfl
    · exact (mul_zero _).symm
  rw [generator_blade,generator_blade,Complex.real_smul]
  simp only [updateTerm,e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def rawRow (u : Input) (l : List FeeTerm) : ℝ :=
  (l.map (fun t => t.1 * tangentTest u rawStar
    (if t.2.1 then imTest t.2.2.1 t.2.2.2 else reTest t.2.2.1 t.2.2.2))).sum

def rawFee (u : Input) (l : FeeData) := (l.map (fun r => r.1*(rawRow u r.2)^2)).sum

theorem row_eq (u : Input) (l : List FeeTerm) : rawRow u l = Real.sqrt 18 * feeRow l u := by
  have t0 (t : FeeTerm) :
      t.1 * tangentTest u rawStar
      (if t.2.1 then imTest t.2.2.1 t.2.2.2 else reTest t.2.2.1 t.2.2.2) =
      Real.sqrt 18 * feeTest t u := by
    simp only [feeTest,tangentTest,LinearMap.coe_mk,AddHom.coe_mk,raw_gen,
      real_inner_smul_right,← Finset.mul_sum]
    ring
  induction l with
  | nil => simp [rawRow,feeRow]
  | cons t l ih =>
    rw [rawRow,feeRow,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
        LinearMap.add_apply,mul_add,t0]
    exact congrArg (_ + ·) ih

theorem raw_fee (u : Input) (l : FeeData) : rawFee u l = 18 * feeWith l u := by
  induction l with
  | nil => simp [rawFee,feeWith]
  | cons t l ih =>
    unfold rawFee feeWith at *
    simp only [List.map_cons,List.sum_cons,row_eq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)] at ih ⊢
    linarith only [ih]

def integerGap (u : Input) :=
  rawK u -16*(N u - (∑ i, inner ℝ (rawStar i) (u i))^2/18)
    + 6561/(256*18^3) * rawA u^2 + 4/54*rawFee u feeWeights - ledger u

theorem integer_eq (u : Input) : integerGap u = mismatch u := by
  have e : (∑ i, inner ℝ (rawStar i) (u i))^2 = 18*radialSq u := by
    have g (i : Fin 210) : rawStar i = Real.sqrt 18 • starState i := by
      rw [Complex.real_smul];rfl
    simp only [g,real_inner_smul_left,← Finset.mul_sum,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18),radialSq]
  rw [integerGap,e,raw_fee,← raw_eq,rawDifference,tangentFee]
  ring

def Coefficients : Prop := ∀ i j : Fin 210, i ≤ j →
    integerGap (axis (i,false)+axis (j,false))=0 ∧
    integerGap (axis (i,true)+axis (j,true))=0

theorem coefficients_iff : Coefficients ↔ Entries := by simp only [Coefficients,Entries,integer_eq]

end FT
#check FT.raw_basis
#print axioms FT.raw_basis
#check FT.raw_gen
#print axioms FT.raw_gen
#check FT.row_eq
#print axioms FT.row_eq
#check FT.raw_fee
#print axioms FT.raw_fee
#check FT.integer_eq
#print axioms FT.integer_eq
#check FT.coefficients_iff
#print axioms FT.coefficients_iff
