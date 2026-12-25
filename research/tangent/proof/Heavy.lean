import UniformQuart
import RobustWeight

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def heavy (x : Input) (m : ℝ) : Input :=
  fun i => if m < ‖x i‖^2 then x i else 0
def light (x : Input) (m : ℝ) : Input :=
  fun i => if m < ‖x i‖^2 then 0 else x i

theorem discarded (x : Input) (m : ℝ) (p : 0 ≤ m) :
    N (light x m) ≤ 210*m := by
  calc
    _ ≤ ∑ _ : Fin 210, m := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold light
      split
      · simpa using p
      · exact le_of_not_gt (by assumption)
    _ = _ := by simp

theorem lossless (x : Input) (m : ℝ) :
    N (heavy x m) + N (light x m) = N x := by
  rw [N,N,N,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold heavy light;split <;> simp

theorem heavy_bound (x : Input) (m : ℝ) (A : Finset Orb)
    (h : load (heavy x m) A ≠ 0) : m < ‖load x A‖^2 := by
  by_cases e : A.card = 4
  · rw [load_at _ (⟨A,e⟩ : Purity16.Blade)] at h ⊢
    unfold heavy at h
    split at h
    · assumption
    contradiction
  exact (h (load_grade _ _ e)).elim

theorem cut_clean (x : Input) (m : ℝ) (p : 0 ≤ m) (h : maxOne x ≤ m^2) :
    ¬ Meet (heavy x m) 1 := by
  rintro ⟨A,B,a,b,w⟩
  have g : Single.term x (A,B) ≤ maxOne x := Finset.le_sup'
    (Single.term x) (Finset.mem_univ _)
  simp only [Single.term,if_pos w] at g
  have u := heavy_bound x m A a
  have v := heavy_bound x m B b
  rw [sq] at h
  exact ((mul_le_mul_of_nonneg_right u.le p).trans_lt (mul_lt_mul_of_pos_left v (lt_of_le_of_lt p u))).not_ge (g.trans h)

theorem disjoint_line (x : Input) (m : ℝ) (a t : ℝ) :
    N (line (heavy x m) ((a:ℂ) • light x m) t) =
      N (heavy x m)+t^2*N ((a:ℂ) • light x m) := by
  simp only [N, line, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold light heavy
  split
  · simp
  simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem cut_errors (x : Input) (n : N x = 1) (m r : ℝ) (p : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/8192) (e : 210*m = r^2) :
    |S x-S (heavy x m)| ≤ 20*r ∧ |W x-W (heavy x m)| ≤ 20*r := by
  let u := ((r⁻¹:ℝ):ℂ) • light x m
  have sm : N u ≤ 1 := by
    have d := discarded x m p
    have g : N u = (r⁻¹)^2 * N (light x m) := (scaling (light x m) r⁻¹).1
    rw [g,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos rp)]
    linarith only [e,d]
  have z : N (heavy x m) ≤ 1 := by
    have d : 0 ≤ N (light x m) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [n,d,lossless x m]
  have ns (t : ℝ) : N (line (heavy x m) u t) ≤ 1+t^2 := by
    unfold u
    rw [disjoint_line]
    exact add_le_add z (mul_le_of_le_one_right (sq_nonneg t) sm)
  have ex : line (heavy x m) u r = x := by
    funext i
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ rp.ne',Complex.ofReal_one,one_mul]
    unfold light heavy
    split <;> simp
  have b := quart_small S S_safe _ u z sm ns r rp.le l
  have c := quart_small W W_safe _ u z sm ns r rp.le l
  rw [ex] at b c
  exact ⟨b,c⟩

end BasisF
#check BasisF.discarded
#print axioms BasisF.discarded
#check BasisF.lossless
#print axioms BasisF.lossless
#check BasisF.heavy_bound
#print axioms BasisF.heavy_bound
#check BasisF.cut_clean
#print axioms BasisF.cut_clean
#check BasisF.disjoint_line
#print axioms BasisF.disjoint_line
#check BasisF.cut_errors
#print axioms BasisF.cut_errors
