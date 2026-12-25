import Ten.PhaseActive

/- The complementary skew matrix has one possible nonzero per row. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

def phMate : Orb → Orb := ![1,0,3,2,5,4,7,6,9,8]

def phMass (a : ℂ) (m : Fin 5) : ℝ :=
  if m < 2 then 1/9 else ‖a+2‖^2/81

theorem phEdge (a : ℂ) (b : ℝ) (hb : b^2 = 1/18) (m : Fin 5) :
    missing (phState a b) (edge m).1 (edge m).2 = phMass a m := by
  rw [missing,CPair.coeff,phLoaded,pair_neg10,norm_neg,phActive,phMass]
  by_cases lt : m < 2
  · rw [if_pos lt,if_pos lt,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,hb]
    norm_num
  · rw [if_neg lt,if_neg lt,norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,hb,mul_pow,mul_pow]
    ring

theorem phZero (a : ℂ) (b : ℝ) (i j : Orb) (lt : i < j) (ne : j ≠ phMate i) :
    missing (phState a b) i j = 0 := by
  have prop : ∀ l, (edge (block l)).1 = l → (edge (block l)).2 = phMate l := by
    decide +kernel
  have bad : (i,j) ≠ edge (block i) := by
    intro h
    exact ne ((congrArg Prod.snd h).trans (prop i (congrArg Prod.fst h.symm)))
  rw [missing,CPair.coeff,phLoaded,pair_neg10,phExpand a b i j lt]
  simp [code,bad,phGet]

theorem phRow (a : ℂ) (b : ℝ) (hb : b^2 = 1/18) (i : Orb) :
    (∑ j, missing (phState a b) i j) = phMass a (block i) := by
  have inv : ∀ l, phMate (phMate l) = l := by decide +kernel
  have orient : ∀ l, (l,phMate l) = edge (block l) ∨ (phMate l,l) = edge (block l) :=
    by decide +kernel
  rw [sum_eq_single_of_mem (phMate i) (mem_univ _)]
  · have eq := phEdge a b hb (block i)
    rcases orient i with h|h
    · rw [← h] at eq
      exact eq
    · rw [← h] at eq
      rw [missing_sym]
      exact eq
  · intro j _ ne
    rcases lt_trichotomy i j with l|rfl|l
    · exact phZero a b i j l ne
    · exact missing_diag _ _
    · rw [missing_sym]
      exact phZero a b j i l (fun e => ne (by rw [e,inv]))

theorem phW (a : ℂ) (b : ℝ) (hb : b^2 = 1/18) :
    W (phState a b) = 2/9 + ‖a+2‖^2/27 := by
  have e := missing_total (phState a b)
  simp only [phRow a b hb] at e
  simp (config := {decide := true}) [Fin.sum_univ_succ,block,phMass] at e
  linarith only [e]

end Ten
#check Ten.phEdge
#print axioms Ten.phEdge
#check Ten.phZero
#print axioms Ten.phZero
#check Ten.phRow
#print axioms Ten.phRow
#check Ten.phW
#print axioms Ten.phW
