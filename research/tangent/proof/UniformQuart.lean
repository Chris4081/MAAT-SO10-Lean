import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def SafeQuart (f : Input → ℝ) :=
  (∀ x u, Quart (fun t => f (line x u t)) (f x) (f u)) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 4*N x^2

theorem W_safe : SafeQuart W := by
  refine ⟨w_quart,fun x => ⟨?_,?_⟩⟩
  · rw [W_tensor];unfold wedgeSq;positivity
  · have a := (Connect.uniform x).2.1
    unfold energy at a
    have d : 0 ≤ S x := by rw [s_trace];positivity
    linarith only [a,d]

theorem S_safe : SafeQuart S := by
  refine ⟨s_quart,fun x => ⟨?_,?_⟩⟩
  · rw [s_trace];positivity
  · have a := (Connect.uniform x).2.2.2
    unfold level at a
    linarith only [a]

theorem coeff_bounds (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line x u t) ≤ 1+t^2) :
    ∃ l q c : ℝ, (∀ t : ℝ, f (line x u t) = f x + t*l + t^2*q + t^3*c + t^4*f u) ∧
      |l| ≤ 19 ∧ |q| ≤ 16 ∧ |c| ≤ 11 := by
  obtain ⟨l,q,c,e⟩ := h.1 x u
  have b (t : ℝ) : 0 ≤ f x+t*l+t^2*q+t^3*c+t^4*f u ∧
      f x+t*l+t^2*q+t^3*c+t^4*f u ≤ 4*(1+t^2)^2 := by
    rw [←e]
    exact ⟨(h.2 _).1,(h.2 _).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ N (line x u t) from Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm t) _) (by norm_num))⟩
  have m (y : Input) (ny : N y ≤ 1) : 0 ≤ f y ∧ f y ≤ 4 :=
    ⟨(h.2 _).1,(h.2 _).2.trans (by
      have z : 0 ≤ N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [ny,z])⟩
  refine ⟨l,q,c,e,?_,?_,?_⟩
  all_goals rw [abs_le];constructor <;> linarith only [b 1,b (-1),b 2,b (-2),m x nx,m u nu]

theorem quart_small (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line x u t) ≤ 1+t^2) (r : ℝ) (p : 0 ≤ r) (s : r ≤ 1/8192) :
    |f (line x u r)-f x| ≤ 20*r := by
  obtain ⟨l,q,c,e,al,aq,ac⟩ := coeff_bounds f h x u nx nu norm
  have au : |f u| ≤ 4 := by
    rw [abs_of_nonneg (h.2 u).1]
    have z : 0 ≤ N u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [(h.2 u).2,nu,z]
  rw [e,show f x+r*l+r^2*q+r^3*c+r^4*f u-f x=r*l+r^2*q+r^3*c+r^4*f u by ring]
  have low (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (k : ℝ) (hb : |b| ≤ k) :
      |a*b| ≤ a*k := by rw [abs_mul,abs_of_nonneg ha];exact mul_le_mul_of_nonneg_left hb ha
  have small : r^2 ≤ r/8192 := by nlinarith
  have k : r^3 ≤ r^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (sq_nonneg r)]
  have g : r^4 ≤ r^3 := by nlinarith only [mul_le_mul_of_nonneg_left k p]
  linarith only [abs_add_le (r*l+r^2*q+r^3*c) (r^4*f u),abs_add_le (r*l+r^2*q) (r^3*c),abs_add_le (r*l) (r^2*q),low (r^4) (by positivity) (f u) _ au,low r p l _ al, low _ (sq_nonneg r) q _ aq, low (r^3) (by positivity) c _ ac,small,k,g,p]

end BasisF
#check BasisF.W_safe
#print axioms BasisF.W_safe
#check BasisF.S_safe
#print axioms BasisF.S_safe
#check BasisF.coeff_bounds
#print axioms BasisF.coeff_bounds
#check BasisF.quart_small
#print axioms BasisF.quart_small
