import Budget
import Inverse
noncomputable section
namespace Columns
open scoped InnerProductSpace
set_option maxHeartbeats 6500000
def cap (L : ℝ) := M+|L-0.8|
def cost (L : ℝ) (x a k : Four) (i : Fin 4) :=
  cap L-1+2*x i-loss R (k i) (a i)

theorem diagonal {x a k : Four} {L : ℝ} (f : Frame x a k L)
    (lam z : Four) (s : ∀ i, (lam i)^2=x i) :
    (∑ i, lam i*z i)^2 ≤ ∑ i, cost L x a k i*(z i)^2 := by
  obtain ⟨w,nn,tot,wg⟩ := budget f
  let D := ∑ i, price x a k i*(z i)^2
  let S := ∑ i, (z i)^2
  let t := ∑ i, lam i*z i
  have one : t^2 ≤ S := by
    have e : ∑ i, (lam i)^2 = 1 := by
      simp only [s,Fin.sum_univ_succ]
      norm_num
      linarith! only [f.top,f.bot]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam z
    rwa [e,one_mul] at h
  have scale : t^2 ≤ (∑ i, w i)*D := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (price x a k i)*|z i|)
    simp only [mul_pow,Real.sq_sqrt (nn _),Real.sq_sqrt (price_pos f _),sq_abs] at h
    apply le_trans _ h
    rw [← sq_abs t]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (nn i),Real.sq_sqrt (price_pos f i),s]
    exact wg i
  have upper : t^2 ≤ D+|L-0.8| * S := by
    have h : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases le_total S D with sd|ds
    · linarith only [sd,one,mul_nonneg (abs_nonneg (L-0.8)) h]
    have nnD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (price_pos f i) (sq_nonneg _)
    have l : ∑ i, w i ≤ 1+|L-0.8| :=
      tot.trans (by rw [abs_sub_comm L]; gcongr; exact max_le (abs_nonneg _) (le_abs_self _))
    linarith only [scale,mul_le_mul_of_nonneg_right l nnD,mul_le_mul_of_nonneg_left ds (abs_nonneg (L-0.8))]
  apply upper.trans
  unfold D S
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by unfold price cost cap; exact le_of_eq (by ring)

-- One summand per diagonal coordinate plus the off-diagonal row norm.
theorem account {x a k : Four} {L : ℝ} (f : Frame x a k L) (lam z u v : Four)
    (s : ∀ i, (lam i)^2=x i)
    (paid : ∀ i, R*(v i)^2 ≤ k i*(u i)^2+loss R (k i) (a i)*(z i)^2) :
    (∑ i, lam i*z i)^2+∑ i, ((1-2*x i)*(z i)^2+(cap L-k i)*(u i)^2+R*(v i)^2)
      ≤ cap L*(∑ i, ((z i)^2+(u i)^2)) := by
  apply (add_le_add_right (diagonal f lam z s) _).trans
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold cost
  linarith only [paid i]

theorem column {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x a k : Four} {L : ℝ} (f : Frame x a k L) (i : Fin 4)
    (T : E →ₗ[ℂ] E) (contract : ∀ z, ‖T z‖ ≤ ‖z‖) (b u : E)
    (z : ℂ) (un : ‖b‖=1) (orth : ⟪b,u⟫_ℂ=0) (ha : ‖T b‖^2=a i) :
    R*‖T (z • b+u)‖^2 ≤ k i*‖u‖^2+loss R (k i) (a i)*‖z‖^2 := by
  have hk : R < k i := by
    have := f.floor i
    unfold M at this
    unfold R
    linarith only [this,le_abs_self (L-0.8)]
  rw [← ha]
  exact contraction T contract b u z un orth R _ (by unfold R; norm_num) hk
#print axioms diagonal
#print axioms account
#print axioms column
end Columns
