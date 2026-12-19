import MAATSO10.ConeTensor
/-! Count internal indices in the ordered representation. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 1300000

def tags (a b c d : Axis) := tag a + tag b + tag c + tag d

lemma weighted_tags (X : Four) : weighted X tags = 24 * interior X := by
  have ha : weighted X (fun a _ _ _ => tag a) = 6 * interior X := by
    unfold weighted S interior
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [T,gram,slices,Fintype.sum_prod_type,← Finset.mul_sum,pow_two]
    ring
  have hb := (weighted12 X (fun a _ _ _ => tag a)).trans ha
  have hc := (weighted23 X (fun _ b _ _ => tag b)).trans hb
  have hd := (weighted34 X (fun _ _ c _ => tag c)).trans hc
  unfold tags
  rw [weighted_add,weighted_add,weighted_add,ha,hb,hc,hd]
  ring

lemma pair_compare {Z : Four} (h : AngularOnly Z) (a b c d : Axis) :
    2 * (countPairs a b c d * e Z a b c d ^ 2) ≤ tags a b c d * e Z a b c d ^ 2 := by
  by_cases hh : 2 ≤ tags a b c d
  · linarith only [pair_max h a b c d,mul_le_mul_of_nonneg_right hh (sq_nonneg (e Z a b c d))]
  have e : 2 * countPairs a b c d ≤ tags a b c d := by
    by_cases ha : inside a <;> by_cases hb : inside b <;>
      by_cases hc : inside c <;> by_cases hd : inside d <;>
      (first | solve | norm_num [countPairs,wtPair,core,tags,tag,ha,hb,hc,hd] | norm_num [tags,tag,ha,hb,hc,hd] at hh)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right e (sq_nonneg _)

lemma interior_lower {Z : Four} (h : AngularOnly Z) :
    weight2 Z ≤ 2 * interior Z := by
  have he : 2 * weighted Z countPairs ≤ weighted Z tags := by
    simp only [weighted,S,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => pair_compare h a b c d
  rw [weighted_count,weighted_tags] at he
  linarith

lemma tag_compare (X : Four) (a b c d : Axis) :
    tags a b c d * e X a b c d ^ 2 ≤
      3 * e X a b c d ^ 2 + (X first)^2 * e unitBlade a b c d ^ 2 := by
  by_cases h : inside a ∧ inside b ∧ inside c ∧ inside d
  · have hz : (X - X first • unitBlade) first = 0 := by simp [unit_single]
    have he := op_zero_core hz (i := (a,b)) (j := (c,d)) ⟨h.1,h.2.1⟩ h.2.2
    rw [sub_eq_add_neg,← neg_one_smul ℝ (X first • unitBlade),op_add,op_scale,op_scale] at he
    change e X a b c d + -1 * (X first * e unitBlade a b c d) = 0 at he
    have ee : e X a b c d = X first * e unitBlade a b c d := by linarith
    simp [tags,tag,h.1,h.2.1,h.2.2.1,h.2.2.2,ee]
    apply le_of_eq; ring
  · have e : tags a b c d ≤ 3 := by
      by_cases ha : inside a <;> by_cases hb : inside b <;>
        by_cases hc : inside c <;> by_cases hd : inside d <;>
        (first | solve | norm_num [tags,tag,ha,hb,hc,hd] | simp [ha,hb,hc,hd] at h)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right e (sq_nonneg _)) (by positivity)

lemma interior_upper (X : Four) : interior X ≤ 3*N X + (X first)^2 := by
  have h : weighted X tags ≤ 3 * S (fun a b c d => e X a b c d ^ 2) +
      (X first)^2 * S (fun a b c d => e unitBlade a b c d ^ 2) := by
    simp only [weighted,S,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => tag_compare X a b c d
  rw [weighted_tags,norm_ordered,norm_ordered,unit_data.1] at h
  linarith

/-- Use the exterior upper bound on the reflected normal line, and P ≥ D on Z. -/
theorem normal_floor {Z : Four} (h : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    8*r^2*N Z ≤ P (r • unitBlade + Z) := by
  obtain ⟨k,hp⟩ := P_split hz
  have pos := hp r 1
  have neg := hp (-r) 1
  rw [one_smul] at pos neg
  have upper := P_upper ((-r) • unitBlade + Z)
  rw [D_split h hz] at upper
  unfold quartCurv at pos neg
  linarith only [pos,neg,upper,(quartic_bounds Z).1,
    mul_le_mul_of_nonneg_left (interior_lower h) (sq_nonneg r)]

end MAAT.Cone
