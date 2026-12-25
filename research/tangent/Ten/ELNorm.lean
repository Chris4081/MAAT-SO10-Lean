import Ten.Blade
import Affine.Shape

/- The signed Hodge pairing converts each complex Euler equation into a
   coordinate of the same six-form. Taking norms after this step preserves
   the cancellations among complementary pairs. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (pair phase phase_norm pair_formula pair_put pair_neg10)
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def Var (x : Input) :=
  ∑ A : Finset Orb, ‖load x A‖^2 * (occSum x A - 56/27)^2

theorem varMoment (x : Input) (n : N x = 1) (dg : Diag x) :
    Var x = (∑ A, (occSum x A)^2 * ‖load x A‖^2) - (56/27)^2 := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have e : Var x = (∑ A, (occSum x A)^2 * ‖load x A‖^2) -
      2*(56/27)*(∑ A, occSum x A * ‖load x A‖^2) + (56/27)^2*(∑ A, ‖load x A‖^2) := by
    simp only [Var,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e,mean,total]
  ring

theorem elGrade (x : Input) :
    grade 6 (CPair.make (CPair.polar (load x)) (load x)) := by
  have upstep {m : ℕ} {u : Space} (hu : grade m u) (i : Orb) :
      grade (m+1) (put i u) := by
    intro A h
    rw [put_at]
    split
    · rename_i hi
      have ha := Finset.card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
      rw [hu _ (by rw [Finset.card_erase_of_mem hi];omega),mul_zero]
    · rfl
  intro A h
  have d (a b : Orb) := upstep (upstep (load_grade x) b) a A h
  simp only [CPair.make,CPair.ups,map_sum,map_smul,PiLp.smul_apply,eval_sum,d,smul_zero,
    Finset.sum_const_zero]

theorem elPair (x : Input) (j : Fin 210) :
    pair (CPair.make (CPair.polar (load x)) (load x)) (load (bladeUnit j)) =
      bladeContraction x j := by
  simp only [CPair.make,CPair.ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,bladeContraction,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have cross : pair (put b (load x)) (put a (load (bladeUnit j))) =
      pair (put b (load (bladeUnit j))) (put a (load x)) := by
    rw [pair_neg10,← pair_put b,pc b a,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  rw [pair_put,cross,CPair.polar,bladeMixed]
  ring

theorem elCoordinate (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) :
    phase Aᶜ * CPair.make (CPair.polar (load x)) (load x) Aᶜ =
      ((W x - (1-k/9)*(occSum x A - 56/27) : ℝ) : ℂ) * conj (load x A) := by
  by_cases a : A.card = 4
  · let j := numbering.symm ⟨A,a⟩
    have e : (numbering j).val = A := by simp [j]
    have d := (elPair x j).trans (bladeStationarity x n p dg k s j)
    rw [pair_formula,Finset.sum_eq_single_of_mem Aᶜ (Finset.mem_univ _)] at d
    · rw [bladeLoad,compl_compl,e,if_pos rfl,mul_one,bladeWeight,e] at d
      rw [load_at _ ⟨A,a⟩]
      exact d
    · intro B _ ne
      have neq : Bᶜ ≠ A := fun he => ne (by rw [← he,compl_compl])
      rw [bladeLoad,e,if_neg neq,mul_zero]
  · have ne : Aᶜ.card ≠ 6 := by
      rw [Finset.card_compl,show Fintype.card Orb = 10 from rfl]
      omega
    rw [elGrade x Aᶜ ne,load_grade x A a,map_zero,mul_zero,mul_zero]

theorem elNorm (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    ‖CPair.make (CPair.polar (load x)) (load x)‖^2 =
      W x ^ 2 + ((9-k)/9)^2 * Var x := by
  let y := CPair.make (CPair.polar (load x)) (load x)
  have byCoord (A : Finset Orb) : ‖y Aᶜ‖^2 =
      (W x - (1-k/9)*(occSum x A - 56/27))^2 * ‖load x A‖^2 := by
    have e := congrArg (fun z : ℂ => ‖z‖^2) (elCoordinate x n p dg k s A)
    simpa only [norm_mul,phase_norm,one_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Complex.norm_conj] using e
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  let e : Finset Orb ≃ Finset Orb := ⟨fun A => Aᶜ,fun A => Aᶜ,compl_compl,compl_compl⟩
  have swap : (∑ A, ‖y Aᶜ‖^2) = ∑ A, ‖y A‖^2 := Equiv.sum_comp e (fun A => ‖y A‖^2)
  have expand : (∑ A, ‖y Aᶜ‖^2) =
      W x^2 * (∑ A, ‖load x A‖^2) - 2*W x*(1-k/9)*
        ((∑ A, occSum x A * ‖load x A‖^2) - 56/27 * (∑ A, ‖load x A‖^2)) +
        ((9-k)/9)^2 * Var x := by
    simp only [Var,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [byCoord]
    ring
  change ‖y‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,← swap,expand,mean,total]
  ring

end Ten
#check Ten.varMoment
#print axioms Ten.varMoment
#check Ten.elGrade
#print axioms Ten.elGrade
#check Ten.elPair
#print axioms Ten.elPair
#check Ten.elCoordinate
#print axioms Ten.elCoordinate
#check Ten.elNorm
#print axioms Ten.elNorm
