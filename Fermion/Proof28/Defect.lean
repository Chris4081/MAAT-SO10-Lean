import FreeL.Support

noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 3000000

def ph (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
lemma ph_unit (z : ℂ) : ‖ph z‖ = 1 := by
  by_cases h : z = 0
  · simp [ph,h]
  · simp [ph,h]
lemma polar (z : ℂ) : (‖z‖ : ℂ) * ph z = z := by
  by_cases h : z = 0
  · simp [h]
  · simp [ph,h, mul_div_cancel₀ _ (show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h)]

def chord (a b c : ℝ) (u v w : ℂ) : ℝ :=
  a*b*‖u-v‖^2 + a*c*‖u-w‖^2 + b*c*‖v-w‖^2

lemma expand3 (a b c : ℝ) (u v w : ℂ)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) :
    (a+b+c)^2 - ‖(a:ℂ)*u+(b:ℂ)*v+(c:ℂ)*w‖^2 = chord a b c u v w := by
  have uu := (Complex.normSq_eq_norm_sq u).trans (by rw [hu, one_pow])
  have vv := (Complex.normSq_eq_norm_sq v).trans (by rw [hv, one_pow])
  have ww := (Complex.normSq_eq_norm_sq w).trans (by rw [hw, one_pow])
  simp only [chord,Complex.sq_norm,Complex.normSq_add,Complex.normSq_mul,
    Complex.normSq_sub,uu,vv,ww,Complex.normSq_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

abbrev E := Fin 10
abbrev Match2 := E × E
def firstM : V → Match2 := ![(4,9),(1,9),(0,9),(0,8),(0,7)]
def secondM : V → Match2 := ![(5,8),(2,8),(2,6),(1,6),(1,5)]
def thirdM : V → Match2 := ![(6,7),(3,7),(3,5),(3,4),(2,4)]
def prod2 {K : Type} [Mul K] (x : E → K) (m : Match2) := x m.1 * x m.2
def phase (z : CPair) : CPair := fun i => ph (z i)
def err (z : CPair) (i : V) :=
  chord (prod2 (mag z) (firstM i)) (prod2 (mag z) (secondM i)) (prod2 (mag z) (thirdM i))
        (prod2 (phase z) (firstM i)) (prod2 (phase z) (secondM i)) (prod2 (phase z) (thirdM i))
def penalty (z : CPair) := ∑ i, err z i

lemma err_nonneg (z : CPair) (i : V) : 0 ≤ err z i := by
  unfold err chord prod2 mag
  positivity
lemma unit_prod (z : CPair) (m : Match2) : ‖prod2 (phase z) m‖=1 := by
  simp [prod2,phase,ph_unit]
lemma polar_prod (z : CPair) (m : Match2) :
    ((prod2 (mag z) m : ℝ) : ℂ)*prod2 (phase z) m = prod2 z m := by
  simp only [prod2,mag,phase,Complex.ofReal_mul]
  rw [mul_mul_mul_comm,polar,polar]

lemma one_set (z : CPair) (i : V) :
    haf (mag z) i ^ 2 - ‖hafC z i‖ ^ 2 = err z i := by
  unfold err
  rw [← expand3 _ _ _ _ _ _ (unit_prod z _) (unit_prod z _) (unit_prod z _),
      polar_prod,polar_prod,polar_prod]
  fin_cases i <;> rfl

theorem phase_identity (z : CPair) : W (mag z) - cw z = 4 * penalty z := by
  unfold W cw penalty
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [one_set]

theorem enhanced_gap (z : CPair) (h : Feasible (mag z)) :
    ∑ i, loss ‖z i‖ + 1080 * penalty z ≤ 9720 * (89/972 - cv z) := by
  have j := gap (mag z) h
  change ∑ i, loss (mag z i) + _ ≤ _
  unfold value at j
  unfold cv
  linarith only [j,phase_identity z]

theorem at_top (z : CPair) (h : Feasible (mag z)) (v : cv z = 89/972) :
    ∀ i, err z i = 0 := by
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => err_nonneg z i)
  have s : ∑ i, err z i = 0 := by
    have d := phase_identity z
    unfold penalty at d
    unfold cv at v
    linarith only [v,d,nn,boundW _ h]
  exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => err_nonneg z j)).mp s i
    (Finset.mem_univ _)
end PairBox.Free
