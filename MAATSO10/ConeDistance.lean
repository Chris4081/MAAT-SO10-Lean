import MAATSO10.ConeWeights

/-! Quantitative projection error. A nearest point on the *unit* orbit
maximizes the first coefficient after rotation, including its sign. -/
noncomputable section
namespace MAAT.Cone
open scoped Matrix
open Heavy
set_option maxHeartbeats 1300000

lemma spectral_tail {Y : Four} {t : Axis → ℝ} (ht : Antitone t)
    (he : TM Y = Matrix.diagonal t) :
    N Y * (N Y - (Y first)^2) ≤ D Y := by
  obtain ⟨sum,defect⟩ := diagonal_defect he
  have item (i : Axis) :
      N Y * (t i - tag i*t i) + t 3 * (N Y * tag i - t i) ≤ t i*(N Y-t i) := by
    obtain ⟨h0,h1⟩ := diagonal_bounds he i
    by_cases h : inside i
    · have h3 := ht (show i ≤ 3 by unfold inside at h; exact Fin.le_def.mpr (by change i.val ≤ 3; omega))
      rw [tag,if_pos h]
      linarith only [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)]
    · have h3 := ht (show (3:Axis) ≤ i by unfold inside at h; exact Fin.le_def.mpr (by change 3 ≤ i.val; omega))
      rw [tag,if_neg h]
      linarith only [mul_nonneg (sub_nonneg.mpr h3) h0]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => item i
  have hi : interior Y = ∑ i, tag i*t i := by
    apply Finset.sum_congr rfl
    intro i _
    change tag i * TM Y i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,tag_sum,sum,← hi,← defect] at total
  linarith only [total,mul_le_mul_of_nonneg_left (interior_upper Y) (nn Y)]

lemma max_abs {X : Four} (h : Nearest 1 X (X₀ 1))
    {g : Rotation} (hg : g*gᵀ = 1) : |changeAxes g X first| ≤ X first := by
  apply abs_le.mpr
  refine ⟨?_,first_max (by norm_num) h hg⟩
  have hh := first_max (by norm_num : (0:ℝ)<1) h (ortho_mul g _ hg (flipOrth 0))
  rw [← change_mul,flipCoord,if_pos (show (0 : Axis) ∈ first.val by decide)] at hh
  linarith

lemma tail {X : Four} (h : Nearest 1 X (X₀ 1)) :
    0 ≤ X first ∧ N X*(N X-(X first)^2) ≤ P X := by
  obtain ⟨g,hg,t,ht,hT⟩ := ordered_axes X
  have bound := max_abs h hg
  have hd := spectral_tail ht hT
  rw [oN _ hg,oD _ hg] at hd
  have he := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at he
  refine ⟨(abs_nonneg _).trans bound,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (nn _))
    (hd.trans (quartic_bounds X).1)

lemma normal {X : Four} (h : Nearest 1 X (X₀ 1)) :
    AngularOnly (X-X first • unitBlade) := by
  let Y := X-X₀ 1
  have he : line (X₀ 1) Y 1 = X := by rw [line,one_smul]; unfold Y; abel
  have hx := angular_projection (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
      (Y := Y) (by rw [he]; exact h)
  have hy : Y first = X first - 1 := by simp [Y,X₀,unit_single]
  rw [hy,sub_smul,one_smul] at hx
  have hsub : Y-(X first • unitBlade-unitBlade) = X-X first • unitBlade := by
    unfold Y X₀; rw [one_smul]; abel
  rwa [hsub] at hx

lemma nearest_frame (X : Four) :
    ∃ Y, Nearest 1 Y (X₀ 1) ∧ N Y = N X ∧ P Y = P X ∧ C Y = C X := by
  obtain ⟨x,hx⟩ := nearest_exists (by norm_num : (0:ℝ)<1) X
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  exact ⟨_,hc,oN g hg X,oP g hg X,oC g hg X⟩

end MAAT.Cone
