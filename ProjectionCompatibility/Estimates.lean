import Mathlib
/-! Scalar parts of the spectral and Pfaffian estimates.
Prefix hypotheses are explicit. All prerequisites appear in the statements. -/
namespace PCT
open Finset

/-- Abel summation in a form that keeps the last weight. -/
lemma prefix_aux (a w : ℕ → ℝ) (hw : Antitone w)
    (h : ∀ k, 0 ≤ ∑ i ∈ range k, a i) (n : ℕ) :
    w (n-1) * (∑ i ∈ range n, a i) ≤ ∑ i ∈ range n, w i * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_sub_cancel, sum_range_succ, sum_range_succ, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (hw (Nat.sub_le n 1)) (h n)).trans ih) le_rfl

theorem prefix_sq (a b : ℕ → ℝ) (ha : Antitone a) (hb : Antitone b)
    (hna : ∀ i, 0 ≤ a i) (hnb : ∀ i, 0 ≤ b i)
    (h : ∀ k, ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, b i) (n : ℕ) :
    ∑ i ∈ range n, a i ^ 2 ≤ ∑ i ∈ range n, b i ^ 2 := by
  have hp (k) : 0 ≤ ∑ i ∈ range k, (b i - a i) := by
    rw [sum_sub_distrib]; exact sub_nonneg.mpr (h k)
  have hc := prefix_aux (fun i => b i - a i) (fun i => b i + a i)
    (fun _ _ hij => add_le_add (hb hij) (ha hij)) hp n
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  exact (mul_nonneg (add_nonneg (hnb (n-1)) (hna (n-1))) (hp n)).trans
    (hc.trans (le_of_eq (sum_congr rfl fun _ _ => by ring)))

theorem pair_slack (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 = (a*d-b*c)^2 := by ring

/-- One normal-form pair can absorb all excess mass. -/
theorem pair_mass (s m : ℝ) (hs : 0 ≤ s) :
    (∃ x y : ℝ, 2*x*y = s ∧ x^2+y^2 = m) ↔ s ≤ m := by
  constructor
  · rintro ⟨x,y,h1,h2⟩
    nlinarith [sq_nonneg (x-y)]
  · intro hm
    have e1 := Real.sq_sqrt (show 0 ≤ m+s by linarith)
    have e2 := Real.sq_sqrt (show 0 ≤ m-s by linarith)
    refine ⟨(√(m+s)+√(m-s))/2,(√(m+s)-√(m-s))/2, ?_, ?_⟩
    · linear_combination (e1-e2)/2
    · linear_combination (e1+e2)/2

theorem mass_list {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (m : ℝ) :
    (∃ x y : ι → ℝ, (∀ i, 2*x i*y i = s i) ∧ (∑ i, (x i^2+y i^2)) = m) ↔
      ∑ i, s i ≤ m := by
  classical
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact sum_le_sum fun i _ => (pair_mass _ _ (hs i)).mp ⟨x i, y i, h i, rfl⟩
  · intro hm
    obtain ⟨j⟩ := ‹Nonempty ι›
    let d (i : ι) := s i + if i = j then m - ∑ k, s k else 0
    have hd (i : ι) : s i ≤ d i := le_add_of_nonneg_right (by split <;> linarith)
    choose x y hxy hsum using fun i => (pair_mass _ (d i) (hs i)).mpr (hd i)
    refine ⟨x,y,hxy,?_⟩
    simp_rw [hsum]
    simp [d, sum_add_distrib]

/-- Weighted tail estimates imply a weighted mass bound, by telescoping. -/
theorem weighted (s c w : ℕ → ℝ) (hw : Monotone w) (h0 : 0 ≤ w 0)
    (n : ℕ) (h : ∀ k ≤ n, ∑ i ∈ Ico k n, s i ≤ ∑ i ∈ Ico k n, c i) :
    ∑ i ∈ range n, w i*s i ≤ ∑ i ∈ range n, w i*c i := by
  let d := fun i => c i - s i
  have aux (k : ℕ) (hk : k ≤ n) :
      w k * (∑ i ∈ Ico k n, d i) ≤ ∑ i ∈ Ico k n, w i * d i := by
    induction hk using Nat.decreasingInduction with
    | self => simp
    | of_succ k hk ih =>
      have hpos : 0 ≤ ∑ i ∈ Ico (k+1) n, d i := by
        unfold d; rw [sum_sub_distrib]; exact sub_nonneg.mpr (h _ hk)
      rw [sum_eq_sum_Ico_succ_bot hk, sum_eq_sum_Ico_succ_bot hk, mul_add]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (hw (Nat.le_succ _)) hpos).trans ih)
  have hpos : 0 ≤ ∑ i ∈ Ico 0 n, d i := by
    unfold d; rw [sum_sub_distrib]; exact sub_nonneg.mpr (h _ (Nat.zero_le _))
  have hh := (mul_nonneg h0 hpos).trans (aux _ (Nat.zero_le _))
  simpa [d, mul_sub, sum_sub_distrib, ← Finset.range_eq_Ico] using hh

/-- Capped one-variable minimization after clearing both positive denominators. -/
theorem capped (U R k X t : ℝ) (hu : 0 < U) (hr : 0 < R)
    (ht : t ≤ X) (hx : X*(U+R) ≤ k*U) :
    R*X^2+U*(k-X)^2 ≤ R*t^2+U*(k-t)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)
  have g := mul_nonneg (show 0 ≤ U+R by linarith) (sq_nonneg (X-t))
  nlinarith only [h,g]

theorem uncapped (U R k x t : ℝ) (hu : 0 < U) (hr : 0 < R)
    (hx : x*(U+R) = k*U) :
    R*x^2+U*(k-x)^2 ≤ R*t^2+U*(k-t)^2 := by
  have g := mul_nonneg (show 0 ≤ U+R by linarith) (sq_nonneg (x-t))
  nlinarith only [g, congrArg (fun z : ℝ => z*(x-t)) hx]

/-- Sharp scalar core for two row pairs. w is the mass of the first pair. -/
theorem pf_speed (a b w : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ w) :
    b^2*w+a^2*(1-w)-2*(a*b)^2 ≤ 4/27 := by
  have h1 := mul_nonneg (show 0 ≤ a^2-b^2 by nlinarith) (sub_nonneg.mpr ha)
  by_cases h : 1/2 ≤ a
  · have h2 := mul_nonneg (sq_nonneg b) (show 0 ≤ 2*a^2-a by nlinarith)
    have h3 := mul_nonneg (sq_nonneg (a-2/3)) (show 0 ≤ a+1/3 by linarith)
    nlinarith only [h1,h2,h3]
  · have h2 := mul_nonneg (show 0 ≤ a^2-b^2 by nlinarith) (show 0 ≤ a-2*a^2 by nlinarith)
    nlinarith only [h1,h2,sq_nonneg (a^2-1/4)]

theorem pf_transfer (m B G z gap : ℝ) (hG : 0 ≤ G)
    (hz : 27*gap^2 ≤ 16*(1-z^2)) (hm : m ≤ B+2*G*z) :
    m ≤ B+G*(2-(27/16)*gap^2) := by
  have h : 2*z ≤ 2-27/16*gap^2 := by nlinarith [sq_nonneg (1-z)]
  nlinarith only [hm,mul_le_mul_of_nonneg_left h hG]

theorem small_coordinate (r u : ℝ) (hr : 1 ≤ r) (hu : 0 ≤ u) (hs : r*u ≤ 1) :
    (1-r*u)^2+r*u*(1-u) ≤ 1-u := by
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hu) (sub_nonneg.mpr hs)]

end PCT
