import RealMatrix

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open scoped Matrix Matrix.Norms.Operator

/-- All skew-Hermitian matrices with diagonal zero are represented, including
    arbitrary complex combinations of overlapping planes. -/
theorem onto_offdiag (A : Mat) (h : A ∈ skewAdjoint Mat) (z : ∀ i, A i i = 0) :
    ∃! v : Params, gen v = A := by
  let v : Params := fun a => A a.val.1 a.val.2
  have t : gen v = A := by
    ext i j : 2
    rcases lt_trichotomy i j with l|l|l
    · simp [gen,l,v]
    · subst j; simp [gen,z]
    · have e := congrArg (fun m : Mat => m i j) (skewAdjoint.mem_iff.mp h)
      simp only [Matrix.star_apply,Complex.star_def,Matrix.neg_apply] at e
      simp [gen,v,l,l.not_gt,e]
  exact ⟨v,t,fun w ew => faithful (ew.trans t.symm)⟩

theorem diagonal_invariant (x : Input) (d : Orb → ℂ) (h : ∀ i, ‖d i‖ = 1) :
    let D : Matrix10 := fun i j => if i = j then d i else 0
    oneMass (Cut16.move D x) = oneMass x := by
  intro D
  have a (ψ : State) (v : Purity16.Four) :
      Unitary16.act D ψ v = (∏ i, d (v i)) * ψ v := by
    rw [Unitary16.act,sum_eq_single v]
    · simp [D]
    · intro w _ ne
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := not_forall.mp (fun eq => ne (funext eq).symm)
      rw [prod_eq_zero (mem_univ i) (show D (v i) (w i) = 0 from if_neg hi),zero_mul]
    simp
  have fixed (k : Fin 210) : ‖Cut16.move D x k‖ = ‖x k‖ := by
    conv_rhs => rw [←compress_tensor x]
    simp only [Cut16.move,compress,a,norm_mul,norm_prod,h,prod_const_one,one_mul]
  have weights (A : Tile) : ‖load (Cut16.move D x) A‖ = ‖load x A‖ := by
    by_cases c : A.card = 4
    · rw [load_at _ (⟨A,c⟩ : Purity16.Blade),load_at _ (⟨A,c⟩ : Purity16.Blade),fixed]
    rw [load_grade _ _ c,load_grade _ _ c]
  simp only [oneMass,Single.term,weights]

theorem root_exists :
    ∃! y : ℝ, y ∈ Set.Ioo 4 5 ∧ 26*y^4-577*y^2+1973=0 := by
  let f (t : ℝ) := 26*t^4-577*t^2+1973
  have c : Continuous f := by unfold f;fun_prop
  obtain ⟨y,h,e⟩ := intermediate_value_Icc (show (4:ℝ) ≤ 5 by norm_num) c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 4) (f 5) by constructor <;> norm_num [f])
  have l : 4 < y := h.1.lt_of_ne (by intro a;rw [←a] at e; norm_num [f] at e)
  have r : y < 5 := h.2.lt_of_ne (by intro a;rw [a] at e; norm_num [f] at e)
  refine ⟨y,⟨⟨l,r⟩,e⟩,?_⟩
  rintro t ⟨⟨a,_⟩,b⟩
  have pos : 0 < 26*(t^2+y^2)-577 := by nlinarith only [a,l]
  have z : (t-y)*(t+y)*(26*(t^2+y^2)-577) = 0 := by
    unfold f at e; linarith only [e,b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right pos.ne')).resolve_right
    (by linarith only [l,a]))

end LinearF
#check LinearF.onto_offdiag
#print axioms LinearF.onto_offdiag
#check LinearF.diagonal_invariant
#print axioms LinearF.diagonal_invariant
#check LinearF.root_exists
#print axioms LinearF.root_exists
