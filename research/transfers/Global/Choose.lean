import Global.Cap

/-! A two-coordinate Householder reflection that sets the first entry
of a complex covector to zero. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

private theorem reflect_data (a b : ℂ) :
    ∃ p : ℝ, ∃ q : ℂ, 0 < p^2+‖q‖^2 ∧
      2*(p:ℂ)*(p*a+q*b) = ((p^2+‖q‖^2 : ℝ):ℂ)*a := by
  by_cases h : b = 0
  · subst b
    exact ⟨1,1,by norm_num,by norm_num⟩
  let c := a/b
  let d := Real.sqrt (1+‖c‖^2)
  have e : d^2 = 1+‖c‖^2 := Real.sq_sqrt (by positivity)
  have w : (1+d)^2+‖-c‖^2 = 2*(1+d)*d := by rw [norm_neg];linarith only [e]
  have z : c*b = a := div_mul_cancel₀ _ h
  refine ⟨1+d,-c,by rw [w];unfold d;positivity,?_⟩
  rw [w,neg_mul,z]
  push_cast
  ring

theorem choose_axis (j k : Orb) (ne : j ≠ k) (a b : ℂ) :
    ∃ u : V Orb, ‖u‖=1 ∧ (∀ i, i ≠ j → i ≠ k → u i = 0) ∧
      a - 2*conj (u j)*(u j*a+u k*b)=0 := by
  obtain ⟨p,q,h,e⟩ := reflect_data a b
  let r := Real.sqrt (p^2+‖q‖^2)
  have pos : 0 < r := Real.sqrt_pos.mpr h
  have sq : r^2 = p^2+‖q‖^2 := Real.sq_sqrt h.le
  let u : V Orb := WithLp.toLp 2 fun i =>
    (if i=j then (p:ℂ)/r else 0) + (if i=k then q/r else 0)
  have uj : u j = (p:ℂ)/r := by simp [u,ne]
  have uk : u k = q/r := by simp [u,ne.symm]
  have rem (i : Orb) (ij : i ≠ j) (ik : i ≠ k) : u i = 0 := by simp [u,ij,ik]
  refine ⟨u,?_,rem,?_⟩
  · have s : ‖u‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ ({j,k} : Finset Orb))
        (fun i _ hi => by rw [rem i (by simp at hi;tauto) (by simp at hi;tauto)];simp),
        sum_insert (by simpa using ne : j ∉ ({k}:Finset Orb)),sum_singleton,uj,uk,
        norm_div,norm_div,div_pow,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Complex.norm_real,Real.norm_eq_abs,sq_abs,← add_div,← sq,div_self (by positivity)]
    nlinarith only [s,norm_nonneg u]
  rw [uj,uk,map_div₀,Complex.conj_ofReal,Complex.conj_ofReal]
  have hp : (r:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [← sq,Complex.ofReal_pow] at e
  field_simp
  linear_combination -e

#print axioms choose_axis
end CPair
