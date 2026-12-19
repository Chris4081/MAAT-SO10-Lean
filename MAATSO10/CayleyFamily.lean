import MAATSO10.CubicMoment
/-! A class specified entirely by three invariants. Coordinate examples are
checked separately by exact polynomial expansion. -/
noncomputable section
namespace MAAT.Benchmark.Ray
set_option maxHeartbeats 1500000

def Family (x : Four) : Prop :=
  ∃ s d z : ℝ, N x = 2*(s^2+d^2+6*z^2) ∧ C x = 24*z^2*(3*s+4*z) ∧
    P x = 3*(N x)^2-48*d^2*(s^2-2*z^2)

def gap (s z : ℝ) := 7-z^2*(3*s+4*z)

lemma sos (s z : ℝ) (hl : 0 ≤ 7-8*z^2) :
    0 ≤ gap s z ^ 2 - 4*(7-s^2-6*z^2)*(s^2-2*z^2) := by
  let L := 7-8*z^2
  have hn : 0 ≤ L := hl
  have cert : gap s z ^ 2 - 4*(7-s^2-6*z^2)*(s^2-2*z^2) =
      (2*s^2+4*z^2-7-L*z^2/2)^2 + z^4*(8-3*s-4*z)^2 +
      2*L*z^2*((s-3/2)^2+(z^2-11/16)^2+5/2*(z-4/5)^2+227/1280) := by
    unfold gap L
    ring
  rw [cert]
  positivity

lemma signed {s d z : ℝ} (hn : s^2+d^2+6*z^2 = 7) :
    |24*z^2*(3*s+4*z)| ≤ 168 ∧
    7*|24*z^2*(3*s+4*z)| - (24*z^2*(3*s+4*z))^2/48 ≤ 588-48*d^2*(s^2-2*z^2) := by
  let c := |24*z^2*(3*s+4*z)|
  have hg : 0 ≤ gap |s| |z| := by
    have e : gap |s| |z| = 3/2*|z| * ((|s|-|z|)^2+d^2) + 7/2*(|z|-1)^2*(|z|+2) := by
      unfold gap
      have hh : |s|^2+d^2+6*|z|^2 = 7 := by simpa only [sq_abs] using hn
      linear_combination -3/2*|z| * hh
    rw [e]
    positivity
  have he : gap |s| |z| ≤ 7-c/24 := by
    unfold gap c
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 24*z^2 by positivity),sq_abs]
    have h := abs_add_le (3*s) (4*z)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]
  refine ⟨show c ≤ 168 by linarith only [he,hg],?_⟩
  have hs : 4*d^2*(s^2-2*z^2) ≤ (7-c/24)^2 := by
    rcases le_or_gt (s^2-2*z^2) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)
    have h0 := sos |s| |z| (by rw [sq_abs]; linarith [sq_nonneg d])
    rw [sq_abs,sq_abs,show 7-s^2-6*z^2 = d^2 by linarith] at h0
    exact (sub_nonneg.mp h0).trans (pow_le_pow_left₀ hg he 2)
  have hc : c^2 = (24*z^2*(3*s+4*z))^2 := sq_abs _
  change 7*c - _ ≤ _
  linarith only [hs,hc]

theorem family_shape {x : Four} (hx : Family x) (h : N x = 14) : Shape x := by
  obtain ⟨s,d,z,hn,hc,hp⟩ := hx
  unfold Shape
  rw [hc,hp,h,show (3:ℝ)*14^2 = 588 by norm_num]
  exact signed (by linarith only [hn,h])

lemma family_scale {x : Four} (hx : Family x) (r : ℝ) : Family (r • x) := by
  obtain ⟨s,d,z,hn,hc,hp⟩ := hx
  refine ⟨r*s,r*d,r*z,?_,?_,?_⟩
  · rw [N_scale,hn]; ring
  · rw [C_scale,hc]; ring
  · rw [P_scale,N_scale,hp]; ring

theorem family_safe {x : Four} (hx : Family x) : 0 ≤ W critical x := by
  by_cases h : x = 0
  · rw [h,← zero_smul ℝ phi]
    exact angular_nonneg (from_shape phi phi_data.1 (by
      unfold Shape
      rw [phi_data.2.1,phi_data.2.2.2]
      norm_num) _ le_rfl)
  obtain ⟨y,t,hy,ht,he⟩ := normalize x h
  have hf := family_scale hx t⁻¹
  rw [he,inv_smul_smul₀ ht.ne'] at hf
  rw [he]
  exact angular_nonneg (from_shape y hy (family_shape hf hy) t ht.le)

end MAAT.Benchmark.Ray
