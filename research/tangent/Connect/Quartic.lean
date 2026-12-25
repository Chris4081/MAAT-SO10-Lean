import Better.Result
import Hessian.Variation

/- Exact straight-line jets for the homogeneous Lagrangian and constraint.
   The variable is real, the 210 amplitudes are complex. -/
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Orbit89 Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 6200000

def energy (x : Input) := 9*(W x+S x) - 29*(N x)^2
def level (x : Input) := S x - (56/27)*(N x)^2

def Quart (f : ℝ → ℝ) (a e : ℝ) : Prop :=
  ∃ l q c : ℝ, ∀ t : ℝ, f t = a + t*l + t^2*q + t^3*c + t^4*e

theorem q_add {f g : ℝ → ℝ} {a b d e : ℝ} (hf : Quart f a d)
    (hg : Quart g b e) : Quart (fun t => f t + g t) (a+b) (d+e) := by
  obtain ⟨l,q,c,p⟩ := hf
  obtain ⟨m,r,u,w⟩ := hg
  exact ⟨l+m,q+r,c+u,fun t => by dsimp only; rw [p,w];ring⟩

theorem q_scale {f : ℝ → ℝ} {a e : ℝ} (k : ℝ) (hf : Quart f a e) :
    Quart (fun t => k*f t) (k*a) (k*e) := by
  obtain ⟨l,q,c,p⟩ := hf
  exact ⟨k*l,k*q,k*c,fun t => by dsimp only; rw [p];ring⟩

theorem q_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (a e : ι → ℝ)
    (h : ∀ i, Quart (f i) (a i) (e i)) :
    Quart (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, e i) := by
  unfold Quart at h
  choose l q c eq using h
  exact ⟨∑ i, l i, ∑ i, q i, ∑ i, c i, fun t => by
    simp only [eq,Finset.sum_add_distrib,Finset.mul_sum]⟩

theorem q_norm (x z y : ℂ) :
    Quart (fun t : ℝ => ‖x + (t:ℂ)*z + (t:ℂ)^2*y‖^2) (‖x‖^2) (‖y‖^2) := by
  refine ⟨2*(conj x*z).re,‖z‖^2+2*(conj x*y).re,2*(conj z*y).re,fun t => ?_⟩
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem n_line (x h : Input) (t : ℝ) :
    N (line x h t) = N x + t*(N (line x h 1)-N x-N h) + t^2*N h := by
  simp only [N,line,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem n_square (x h : Input) : Quart (fun t => (N (line x h t))^2) (N x^2) (N h^2) := by
  let k := N (line x h 1)-N x-N h
  exact ⟨2*N x*k,k^2+2*N x*N h,2*N h*k,fun t => by dsimp only; rw [n_line]; unfold k; ring⟩

theorem w_quart (x h : Input) : Quart (fun t => W (line x h t)) (W x) (W h) := by
  simp only [W_tensor, wedgeSq, exterior_line, div_eq_inv_mul]
  apply q_scale
  apply q_sum
  intro i
  exact q_norm _ _ _

theorem s_trace (x : Input) : S x = ∑ i, ∑ j, ‖T x i j‖^2 := by
  rw [S_purity,P₁,p₁,purity,trace_hs,Complex.ofReal_re]
  simp only [T,tensorX,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  norm_num

theorem s_quart (x h : Input) : Quart (fun t => S (line x h t)) (S x) (S h) := by
  simp only [s_trace,congrFun (T_line x h) _,MovingTrace.curve,Matrix.of_apply]
  apply q_sum
  intro i
  apply q_sum
  intro j
  exact q_norm _ _ _

theorem quartics (x h : Input) :
    Quart (fun t => energy (line x h t)) (energy x) (energy h) ∧
    Quart (fun t => level (line x h t)) (level x) (level h) := by
  constructor
  · simpa only [energy,sub_eq_add_neg,neg_mul] using
      q_add (q_scale 9 (q_add (w_quart x h) (s_quart x h))) (q_scale (-29) (n_square x h))
  · simpa only [level,sub_eq_add_neg,neg_mul] using
      q_add (s_quart x h) (q_scale (-(56/27)) (n_square x h))

theorem fixed_energy (x : Input) (n : N x = 1) (p : P₁ x = 7/54) :
    energy x = (972*P₂ x-89)/3 ∧ level x = 0 := by
  unfold energy level W
  rw [Paper16.identity x n,S_purity,p,n]
  constructor <;> ring

theorem base_value : energy starState = 0 ∧ level starState = 0 := by
  have a := fixed_energy starState star_data.1.1 star_data.1.2.1
  rw [star_data.2] at a
  simpa using a
end Connect
#check Connect.q_add
#print axioms Connect.q_add
#check Connect.q_scale
#print axioms Connect.q_scale
#check Connect.q_sum
#print axioms Connect.q_sum
#check Connect.q_norm
#print axioms Connect.q_norm
#check Connect.n_line
#print axioms Connect.n_line
#check Connect.n_square
#print axioms Connect.n_square
#check Connect.w_quart
#print axioms Connect.w_quart
#check Connect.s_trace
#print axioms Connect.s_trace
#check Connect.s_quart
#print axioms Connect.s_quart
#check Connect.quartics
#print axioms Connect.quartics
#check Connect.fixed_energy
#print axioms Connect.fixed_energy
#check Connect.base_value
#print axioms Connect.base_value
