import Mathlib.Tactic
noncomputable section
namespace Columns
set_option maxHeartbeats 6000000

def loss (r k a : ℝ) := r*k*a/(k-r+r*a)
def poly (m r k p c u a : ℝ) :=
  let t := k-r+r*a
  let n := (m-1)*t-r*k*a
  4*p*n*t-((1-2*c-2*u*a)*t+p*n)^2
def Valid (m r k p c u : ℝ) :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ poly m r k p c u a

theorem charge (m r k p c u a x : ℝ) (hr : 0 ≤ r) (hk : r < k)
    (hp : 0 < p) (h : Valid m r k p c u) (ha : 0 ≤ a) (hb : a ≤ 1) :
    x ≤ (p*x+c+u*a)*(m-1+2*x-loss r k a) := by
  let t := k-r+r*a
  let n := (m-1)*t-r*k*a
  have ht : 0 < t := add_pos_of_pos_of_nonneg (sub_pos.mpr hk) (mul_nonneg hr ha)
  have discr : 0 ≤ 4*p*n*t-((1-2*c-2*u*a)*t+p*n)^2 := h a ha hb
  have w : x*t ≤ (p*x+c+u*a)*(n+2*t*x) := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*p*t by positivity)
    linarith only [discr,sq_nonneg ((4*p*x+2*c+2*u*a-1)*t+p*n)]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc (p*x+c+u*a),sub_mul]
  have e : loss r k a*t = r*k*a := div_mul_cancel₀ _ ht.ne'
  rw [e]
  unfold n at w
  linarith only [w]

-- The weight of a fixed column grows with r and decreases with k.
theorem mono (r r' k k' a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (r0 : 0 ≤ r) (hr : r ≤ r') (hk : k' ≤ k) (p : r' < k') :
    loss r k a ≤ loss r' k' a := by
  have t : 0 < k-r+r*a := by nlinarith
  have t' : 0 < k'-r'+r'*a := by nlinarith
  unfold loss
  apply (div_le_div_iff₀ t t').mpr
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr)
    (mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ k' by linarith))) ha
  have h' := mul_nonneg (mul_nonneg (mul_nonneg r0 (r0.trans hr)) (sub_nonneg.mpr hk))
    (mul_nonneg ha (sub_nonneg.mpr hb))
  linarith only [h,h']

theorem diagCS {n : ℕ} (lam z w B : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ B i)
    (tot : ∑ i, w i ≤ 1) (test : ∀ i, (lam i)^2 ≤ w i * B i) :
    (∑ i, lam i * z i)^2 ≤ ∑ i, B i*(z i)^2 := by
  let t := ∑ i, lam i*z i
  have single (i : Fin n) : 2*t*(lam i*z i) ≤ w i*t^2+B i*(z i)^2 := by
    have d := mul_le_mul_of_nonneg_right (test i) (sq_nonneg (t*z i))
    have nn := add_nonneg (mul_nonneg (hw i) (sq_nonneg t)) (mul_nonneg (hb i) (sq_nonneg (z i)))
    apply le_of_sq_le_sq _ nn
    linarith only [d,sq_nonneg (w i*t^2-B i*(z i)^2)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => single i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at sum
  change 2*t*t ≤ _ at sum
  change t^2 ≤ _
  linarith only [sum,mul_le_mul_of_nonneg_right tot (sq_nonneg t)]
#print axioms charge
#print axioms mono
#print axioms diagCS
end Columns
