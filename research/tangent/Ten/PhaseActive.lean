import Ten.PhaseChart

/- Reuse the certified signs of PairLift.present. Only amplitudes change,
   with no complex conjugation in the bilinear exterior pairing. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500
open YangOrbit (signI)

def phGet (a : ℂ) (b : ℝ) : Option (Fin 10) → ℂ
  | none => 0
  | some l => phVec a b l

theorem phTerm (a : ℂ) (b : ℝ) (i j k : Orb) (lt : i < j) :
    phase (blade k) * phSpace a b (blade k) *
      put i (put j (phSpace a b)) (blade k)ᶜ = phVec a b k * phGet a b (code i j k) := by
  rw [phAt,put_at,put_at]
  cases h : code i j k with
  | none =>
    by_cases q : i ∈ (blade k)ᶜ
    · by_cases r : j ∈ (blade k)ᶜ.erase i
      · simp [phOutside a b _ (absent i j k lt h q r),phGet]
      · simp [r,phGet]
    · simp [q,phGet]
  | some l =>
    obtain ⟨q,r,c,d⟩ := present i j k l lt h
    have sgI (u : Orb) (s : Finset Orb) : sg u s = (signI u s : ℂ) := by simp [sg,signI]
    have e := congrArg (Int.cast : ℤ → ℂ) d
    push_cast at e
    rw [if_pos q,if_pos r,c,phAt]
    simp only [phase,sgI,phGet]
    linear_combination phVec a b k * phVec a b l * e

theorem phExpand (a : ℂ) (b : ℝ) (i j : Orb) (lt : i < j) :
    pair (put i (phSpace a b)) (put j (phSpace a b)) =
      ∑ k, phVec a b k * phGet a b (code i j k) := by
  rw [pair_put,pair_formula,phSum a b _ (by intro A h; simp [h])]
  exact sum_congr rfl fun k _ => phTerm a b i j k lt

theorem phActive (a : ℂ) (b : ℝ) (m : Fin 5) :
    pair (put (edge m).1 (phSpace a b)) (put (edge m).2 (phSpace a b)) =
      if m < 2 then 6*(b:ℂ)^2 else 2*(a+2)*(b:ℂ)^2 := by
  have prop : ∀ l, (edge l).1 < (edge l).2 ∧ block (edge l).1 = l := by decide +kernel
  rw [phExpand _ _ _ _ (prop m).1]
  simp only [code,(prop m).2,Prod.mk.eta, ↓reduceIte]
  fin_cases m <;> simp [Fin.sum_univ_succ,mate,phGet,phVec] <;> ring

end Ten
#check Ten.phTerm
#print axioms Ten.phTerm
#check Ten.phExpand
#print axioms Ten.phExpand
#check Ten.phActive
#print axioms Ten.phActive
