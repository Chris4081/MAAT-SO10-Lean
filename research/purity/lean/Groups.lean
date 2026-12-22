import Factors
import Pairing
noncomputable section
namespace VB
open SharedJ
open scoped ComplexConjugate
set_option maxHeartbeats 4200000

-- No joint phase convention for the three edges is assumed.
theorem triangle (a z : Fin 3 → ℂ) :
    out3 a z ≤ 8/7*(‖a 0‖^2+‖a 1‖^2+2*‖a 2‖^2)*mass z := by
  have h : mass z = ‖z 0‖^2+‖z 1‖^2+‖z 2‖^2 := by simp [mass,Fin.sum_univ_succ]; ring
  rw [h]
  unfold out3
  linarith only [edge (a 0) (a 1) (z 0) (z 1),edge (a 0) (a 2) (z 0) (z 2),
    edge (a 1) (a 2) (z 1) (z 2),sq_nonneg (‖a 0‖*‖z 0‖-‖a 1‖*‖z 1‖),
    sq_nonneg (‖a 0‖*‖z 0‖+‖a 1‖*‖z 1‖-4*‖a 2‖*‖z 2‖),
    sq_nonneg (‖a 0‖*‖z 1‖-‖a 1‖*‖z 0‖),
    sq_nonneg (3*‖a 2‖*‖z 0‖-‖a 0‖*‖z 2‖),
    sq_nonneg (3*‖a 2‖*‖z 1‖-‖a 1‖*‖z 2‖)]

def rate (L s : ℝ) := min (4/3) (8/7*(L+2*s))
theorem triBlock (a z : Fin 3 → ℂ) (L s : ℝ) (un : mass a ≤ 1)
    (top : ‖a 0‖^2+‖a 1‖^2 ≤ L) (low : ‖a 2‖^2 ≤ s) :
    out3 a z ≤ rate L s*mass z := by
  have n : 0 ≤ mass z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold rate
  rw [min_mul_of_nonneg _ _ n]
  exact le_min (factor3 a z un) ((triangle a z).trans (mul_le_mul_of_nonneg_right (by linarith) n))

theorem rates (L s t : ℝ) (nn : 0 ≤ t) (ord : t ≤ s) (h : L+s+t=1) (ll : 0 ≤ L) :
    L ≤ rate L t ∧ rate L t ≤ rate L s ∧ rate L s ≤ 4/3 ∧ rate L s+rate L t ≤ 16/7 := by
  unfold rate
  exact ⟨le_min (by linarith) (by linarith),min_le_min le_rfl (by linarith),min_le_left _ _,
    by linarith only [h,min_le_right (4/3:ℝ) (8/7*(L+2*s)),min_le_right (4/3:ℝ) (8/7*(L+2*t))]⟩

-- Twelve complementary column pairs in sector one. The first six
-- columns contain w4. Signs are absorbed into those columns.
theorem complementary {n : ℕ} (a b : Fin n → V) :
    ‖∑ i, wedge (a i) (b i)‖^2 ≤ (∑ i, ‖a i‖^2)*(∑ i, ‖b i‖^2) := by
  have h := (norm_sum_le Finset.univ (fun i => wedge (a i) (b i))).trans
    (Finset.sum_le_sum (fun i _ => col (a i) (b i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖a i‖) (fun i => ‖b i‖))

theorem direct (a b : Fin 6 → V) (P Q R : ℝ) (hr : 0 ≤ R)
    (ha : ∑ i, ‖a i‖^2 = P+R) (hb : ∑ i, ‖b i‖^2 = Q-R) :
    let t := 2*‖∑ i, wedge (a i) (b i)‖
    t ≤ P+Q ∧ (Q ≤ P → t^2 ≤ 4*P*Q) := by
  have c := complementary a b
  rw [ha,hb] at c
  have na : 0 ≤ P+R := ha ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nb : 0 ≤ Q-R := hb ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp only
  constructor
  · apply le_of_sq_le_sq _ (by linarith)
    linarith only [c,sq_nonneg (P+R-(Q-R))]
  · intro h
    linarith only [c,mul_nonneg hr (sub_nonneg.mpr h),sq_nonneg R]

-- Independent audit of the complex bilinear (not sesquilinear) phase step.
-- Homogeneous choice (x,y) = (s * conj r, norm s).
theorem phase (r s : ℂ)
    (h : ∀ x y : ℂ, ‖2*r*x*y+s*y^2‖ ≤ ‖x‖^2+‖y‖^2) :
    ‖s‖ ≤ 1-‖r‖^2 := by
  by_cases hz : s=0
  · subst s
    have z := h (conj r) 1
    simp at z
    rw [norm_zero]
    linarith only [z]
  have z := h (s*conj r) (‖s‖ : ℂ)
  have he : 2*r*(s*conj r)*(‖s‖:ℂ)+s*(‖s‖:ℂ)^2 =
      s*((2*‖r‖^2*‖s‖+‖s‖^2:ℝ):ℂ) := by
    push_cast
    rw [show (‖r‖ : ℂ)^2 = r*conj r by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; norm_cast]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at z
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  linarith only [z]
#print axioms triangle
#print axioms triBlock
#print axioms rates
#print axioms complementary
#print axioms direct
#print axioms phase
end VB
