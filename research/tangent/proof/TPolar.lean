import TConclusion

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

def rawStar : Input := (↑(Real.sqrt 18) : ℂ) • starState

def rawK (u : Input) :=
  (2*energy u-energy (line rawStar u 1)-energy (line rawStar u (-1)))/36

def rawA (u : Input) :=
  (8*(level (line rawStar u 1)-level (line rawStar u (-1)))-
      level (line rawStar u 2)+level (line rawStar u (-2)))/12

theorem restore (u : Input) (t : ℝ) :
    let r := Real.sqrt 18
    energy (line rawStar u t) = r^4*energy (line starState u (t/r)) ∧
    level (line rawStar u t) = r^4*level (line starState u (t/r)) := by
  intro r
  have pos : r ≠ 0 := by unfold r; positivity
  have co : (r:ℂ) ≠ 0 := by exact_mod_cast pos
  have e : line rawStar u t = (r:ℂ) • line starState u (t/r) := by
    funext j
    simp only [line,rawStar,Pi.smul_apply,smul_eq_mul,Complex.ofReal_div,mul_add,← mul_assoc]
    rw [mul_div_cancel₀ _ co]
  rw [e]
  obtain ⟨n,s,w⟩ := scaling (line starState u (t/r)) r
  unfold energy level
  rw [n,s,w]
  constructor <;> ring

theorem raw_coefficient (u : Input) :
    rawK u = -Q u ∧ rawA u = Real.sqrt 18 ^ 3 * A₁ u := by
  let r := Real.sqrt 18
  have pos : r ≠ 0 := by unfold r; positivity
  obtain ⟨b,en,_⟩ := energy_poly u
  obtain ⟨q,c,lv⟩ := level_poly u
  constructor
  · rw [rawK,(restore u 1).1,(restore u (-1)).1,en,en]
    have eq : r^2 = 18 := Real.sq_sqrt (by norm_num)
    change (2*energy u-r^4*((1/r)^2*Q u+(1/r)^3*b+(1/r)^4*energy u)-
      r^4*((-1/r)^2*Q u+(-1/r)^3*b+(-1/r)^4*energy u))/36 = -Q u
    field_simp
    linear_combination -2 * Q u * eq
  · rw [rawA,(restore u 1).2,(restore u (-1)).2,(restore u 2).2,(restore u (-2)).2,lv,lv,lv,lv]
    have h : Real.sqrt 18 ≠ 0 := by positivity
    field_simp
    ring

def rawDifference (u : Input) : ℝ :=
  rawK u -16*(N u-radialSq u) + 6561/(256*18^3) * rawA u^2 +
    4/3*tangentFee u - ledger u

theorem raw_eq (u : Input) : rawDifference u = mismatch u := by
  obtain ⟨e,g⟩ := raw_coefficient u
  rw [rawDifference,mismatch,margin16,e,g,mul_pow,← pow_mul,Nat.mul_comm 3 2,pow_mul,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)]
  ring

def RawPoints : Prop := ∀ i j : Fin 210, i ≤ j →
    rawDifference (axis (i,false)+axis (j,false))=0 ∧
    rawDifference (axis (i,true)+axis (j,true))=0

theorem raw_iff : RawPoints ↔ Entries := by simp only [RawPoints,Entries,raw_eq]

end FT
#check FT.restore
#print axioms FT.restore
#check FT.raw_coefficient
#print axioms FT.raw_coefficient
#check FT.raw_eq
#print axioms FT.raw_eq
#check FT.raw_iff
#print axioms FT.raw_iff
