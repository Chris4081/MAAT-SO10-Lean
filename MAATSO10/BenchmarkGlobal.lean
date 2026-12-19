import MAATSO10.BenchmarkTenth
import MAATSO10.HeavyJets

/-! Full two-field stability for the fixed numerical example.
First use the requested split at N = 2. A second split gives a wider range. -/
noncomputable section
namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 1300000

def K (k n : ℝ) : ℝ := k*3^2/(8*(6^2+k*n))
def W (k : ℝ) := reduced 1 a b 3 6 3 k
def E (k : ℝ) := energy 1 a b 3 6 3 k

lemma formula (n : ℝ) : K 4 n = 9/(72+8*n) := by
  unfold K
  rw [show (8:ℝ)*(6^2+4*n) = 4*(72+8*n) by ring,show (4:ℝ)*3^2=4*9 by norm_num]
  exact mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)

lemma expansion (k : ℝ) (X : Four) :
    W k X = 3*(N X-1)^2+a*P X+b*C X+K k (N X)*(C X)^2 := by
  simp only [W,reduced,K,V,one_pow,mul_one]

theorem inner_K {n : ℝ} (hn : 0 ≤ n) (hu : n ≤ 2) :
    1/10 < (9:ℝ)/88 ∧ 9/88 ≤ K 4 n := by
  rw [formula]
  exact ⟨by norm_num,(le_div_iff₀ (by positivity : 0 < 72+8*n)).mpr (by linarith)⟩

lemma inner (k : ℝ) (X : Four) (hx : ¬ Orbit 1 X) (hk : 1/10 ≤ K k (N X)) :
    0 < W k X := by
  apply lt_of_lt_of_le (tenth_positive X hx)
  rw [expansion]
  simp only [Vhat,V,one_pow,mul_one,div_one]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

/-- Lower bound obtained by completing the square with the field-dependent K. -/
theorem exterior {k : ℝ} (hk : 0 < k) (X : Four) :
    3*(N X-1)^2-0.148^2*(8/k+2*N X/9) ≤ W k X := by
  have hn := nn X
  have hp := (quartic_bounds X).2.trans (quartic_bounds X).1
  have ha : 0 < a := by norm_num [a]
  have hb : b^2 ≤ 0.148^2 := by norm_num [b]
  have hd : 0 < K k (N X) := by unfold K; positivity
  have hi : 4*K k (N X)*(8/k+2*N X/9) = 1 := by
    have hu : 0 < (6:ℝ)^2+k*N X := by positivity
    unfold K
    field_simp
    ring
  have square : 0 ≤ b*C X + K k (N X)*(C X)^2 + b^2*(8/k+2*N X/9) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*K k (N X) by positivity)
    linarith only [sq_nonneg (b+2*K k (N X)*C X),congrArg (fun q : ℝ => b^2*q) hi]
  rw [expansion]
  linarith only [square,mul_nonneg ha.le hp,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 8/k+2*N X/9 by positivity)]

theorem outer_four (X : Four) (hn : 2 ≤ N X) : 2.94645 < W 4 X := by
  apply lt_of_lt_of_le _ (exterior (by norm_num : (0:ℝ)<4) X)
  linarith only [hn,sq_nonneg (N X-2)]

theorem positive_four (X : Four) (hx : ¬ Orbit 1 X) : 0 < W 4 X := by
  rcases le_total (N X) 2 with hn|hn
  · have h := inner_K (nn X) hn
    exact inner 4 X hx (h.1.le.trans h.2)
  · exact lt_trans (by norm_num : (0:ℝ)<2.94645) (outer_four X hn)

/-- The requested statement in the original coordinates and exact decimals. -/
theorem ground_four :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 4) :=
  high_of_positive (by norm_num) (by norm_num) positive_four

/-- A second certificate. The split was chosen after the first calculation.
No optimality is claimed. -/
theorem positive_range {k : ℝ} (hk : 3.56 ≤ k) (X : Four) (hx : ¬ Orbit 1 X) :
    0 < W k X := by
  have hk0 : 0 < k := by linarith only [hk]
  have hn := nn X
  rcases le_total (N X) 1.137 with h|h
  · apply inner k X hx
    unfold K
    apply (le_div_iff₀ (by positivity : 0 < 8*((6:ℝ)^2+k*N X))).mpr
    linarith only [hk,mul_le_mul_of_nonneg_left h hk0.le]
  · have hu : 8/k ≤ (200:ℝ)/89 := (div_le_iff₀ hk0).mpr (by linarith only [hk])
    apply lt_of_lt_of_le _ (exterior hk0 X)
    linarith only [h,hu,sq_nonneg (N X-1.137)]

theorem ground_range {k : ℝ} (hk : 3.56 ≤ k) : ExactPair 1 (E k) :=
  high_of_positive (by norm_num) (by linarith only [hk]) (positive_range hk)

theorem low_fails : ¬ Minimum (E (1/2)) (X₀ 1,0) := by
  intro hm
  have h := hm (trial,(1/2:ℝ) • U trial)
  unfold E at h
  rw [zero_reference] at h
  exact (not_lt.mpr h) (low_benchmark.trans (by norm_num))

/-- Fixed couplings, static reduced jets, symmetry equivalence and exact vacuum comparison. -/
theorem benchmark_pair :
    (∀ f, Symmetry (E (1/2)) f ↔ Symmetry (E 4) f) ∧
    (∀ X, Orbit 1 X → SameJet 3 (W (1/2)) (W 4) X) ∧
    (¬ Minimum (E (1/2)) (X₀ 1,0)) ∧
    (∀ X Y, Minimum (E 4) (X,Y) ↔ Orbit 1 X ∧ Y = 0) := by
  refine ⟨benchmark,?_,low_fails,fun X Y => ground_four (X,Y)⟩
  intro X hx n hn
  unfold W
  exact (reduced_jet (by norm_num) (by norm_num) hx n hn).trans
    (reduced_jet (by norm_num) (by norm_num) hx n hn).symm

end MAAT.Benchmark
