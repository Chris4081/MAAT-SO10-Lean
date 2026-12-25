import JointConclusion
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


/-- No normalization of the surviving vector is needed here. -/
def Protected (x : Input) (D : ℝ) :=
  ∀ g : Mask, N (gone x g) ≤ D → 1 < W (stay x g)

theorem sample (z u : Input) (norm : ∀ t : ℝ, N (line z u t) ≤ 1+t^2)
    (low : W z ≤ 1) :
    27*(W (line z u (1/25))-1) ≤ 4 ∧
    27*(W (line z u (1/22))-1) ≤ 4.5 ∧
    27*(W (line z u (1/20))-1) ≤ 5 ∧
    27*(W (line z u (1/18))-1) ≤ 5.5 := by
  obtain ⟨l,q,c,e⟩ := w_quart z u
  dsimp only at e
  have b (t : ℝ) : 0 ≤ W z + t*l + t^2*q + t^3*c + t^4*W u ∧
      W z + t*l + t^2*q + t^3*c + t^4*W u ≤ 9/5*(1+t^2)^2 := by
    rw [← e]
    exact ⟨(W_safe.2 _).1,(LinearF.envelope _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ N (line z u t) from sum_nonneg fun _ _ => sq_nonneg _) (norm t) _) (by norm_num))⟩
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [e]; linarith only [low,(b (-2.62)).2,(b 0.38).2,(b (-0.45)).1,(b 2.24).1]

theorem protect (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ℝ) (hp : 0 < h)
    (sel : (h=25 ∧ 89 < 972*P₂ x) ∨ (h=22 ∧ 89.5 < 972*P₂ x) ∨
           (h=20 ∧ 90 < 972*P₂ x) ∨ (h=18 ∧ 90.5 < 972*P₂ x)) :
    Protected x (1/h^2) := by
  intro g d
  let u := (h:ℂ) • gone x g
  have nu : N u ≤ 1 := by
    rw [show N u = _ from (scaling (gone x g) h).1,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < h^2)).mp d
  have z : N (stay x g) ≤ 1 := by
    have a : 0 ≤ N (gone x g) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [n,a,conserve x g]
  have ns (t : ℝ) : N (line (stay x g) u t) ≤ 1+t^2 := by
    have e : N (line (stay x g) u t) = N (stay x g) + t^2*N u := by
      simp only [N, line, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold u
      rw [Pi.smul_apply,smul_eq_mul]
      unfold gone stay
      split
      · simp
      simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [e]
    exact add_le_add z (mul_le_of_le_one_right (sq_nonneg t) nu)
  have ex : line (stay x g) u (1/h) = x := by
    funext i
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,
      one_div,inv_mul_cancel₀ hp.ne',Complex.ofReal_one,one_mul]
    unfold stay gone
    split <;> simp
  by_contra! lo
  have eq : 972*P₂ x = 58+27*W x := Attack91.score x n p
  obtain ⟨a,b,c,d'⟩ := sample _ _ ns lo
  rcases sel with ⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩
  · rw [e] at ex; rw [ex] at a; linarith only [eq,hi,a]
  · rw [e] at ex; rw [ex] at b; linarith only [eq,hi,b]
  · rw [e] at ex; rw [ex] at c; linarith only [eq,hi,c]
  · rw [e] at ex; rw [ex] at d'; linarith only [eq,hi,d']

end Audit
#check Audit.sample
#print axioms Audit.sample
#check Audit.protect
#print axioms Audit.protect
