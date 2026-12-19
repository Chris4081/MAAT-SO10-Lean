import MAATSO10.NinthChecks

/-! Saturation at three inner indices forces the cubic to vanish.
The final witness avoids this additional boundary exclusion. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 4800000

lemma three_only {X : Four} (h : X first = 0) (hs : interior X = 3*N X)
    (a b c d : Axis) (he : e X a b c d ≠ 0) : tags a b c d = 3 := by
  let f : A4 := fun i j k l => 3*e X i j k l^2 - tags i j k l*e X i j k l^2
  have hp (i j k l : Axis) : 0 ≤ f i j k l := by
    have hh := tag_compare X i j k l
    rw [h] at hh
    unfold f
    linarith only [hh]
  have zero : S f = 0 := by
    have eq : S f = 3*S (fun i j k l => e X i j k l^2)-weighted X tags := by
      simp only [f,S,weighted,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [eq,norm_ordered,weighted_tags,hs]
    ring
  have one (g : Axis → ℝ) (hg : ∀ i, 0 ≤ g i) (hh : ∑ i, g i = 0) (i : Axis) :
      g i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg i)).mp hh i (Finset.mem_univ _)
  unfold S at zero
  have h1 := one _ (fun i => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hp i j k l) zero a
  have h2 := one _ (fun j => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => hp a j k l) h1 b
  have h3 := one _ (fun k => Finset.sum_nonneg fun l _ => hp a b k l) h2 c
  have h4 := one _ (hp a b c) h3 d
  unfold f at h4
  apply mul_right_cancel₀ (pow_ne_zero 2 he)
  linarith only [h4]

lemma cubic_zero {X : Four} (h : X first = 0) (hs : interior X = 3*N X) : C X = 0 := by
  unfold C gram
  simp only [Finset.sum_mul]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  unfold Q
  by_contra ht
  have x := three_only h hs _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
  have y := three_only h hs _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul ht))
  have z := three_only h hs _ _ _ _ (right_ne_zero_of_mul ht)
  unfold tags at x y z
  have eq : tag i.1+tag i.2 = 3/2 := by linarith only [x,y,z]
  by_cases a : inside i.1 <;> by_cases b : inside i.2 <;> norm_num [tag,a,b] at eq

theorem saturation {X x : Four} (hx : Nearest 1 X x)
    (hr : 4*(dot X x)^2 ≤ N X) {g : Rotation} (hg : g*gᵀ = 1)
    (hs : 3*N X ≤ interior (changeAxes g X)) : C X = 0 := by
  obtain ⟨u,m⟩ := hx.1
  have hu := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes u x = X₀ 1 := by
    apply op_injective
    have hh := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hh,one_mul,mul_assoc,hh,mul_one]
  have hc := change_nearest (by norm_num) hx hu
  rw [he] at hc
  have hr' : dot X x = changeAxes u X first := by
    unfold dot
    rw [← change_dot u hu X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  rw [hr'] at hr
  have hgu : (uᵀ*g)*(uᵀ*g)ᵀ = 1 := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,← mul_assoc,mul_assoc uᵀ,
      hg,mul_one,m.1]
  have hh := triple_sum_max hc hgu
  rw [change_mul,← mul_assoc,hu,one_mul] at hh
  have count := count_tail (changeAxes g X)
  rw [oN _ hg] at count
  rw [← oC g hg X]
  apply cubic_zero
  · apply sq_eq_zero_iff.mp
    linarith only [count,hr,hs,hh,sq_nonneg (changeAxes g X first)]
  · rw [oN _ hg]
    linarith only [count,hr,hs,hh,sq_nonneg (changeAxes g X first)]

def trialT (i : Axis) : ℝ :=
  if i.val < 4 then 0.74 else if i.val < 6 then 0.26 else if i.val = 6 then 0.24 else
    if i.val < 9 then 0.10 else 0.08
def trialW (i : Axis) : ℝ :=
  if i.val < 6 then 1.15 else if i.val = 6 then 1.08 else if i.val < 9 then 0.52 else 0.4264

lemma trial_axis : AxisData 1 (0.56^2) 1.5904 1.1808 trialT ∧
    AxisProfile 1 1.1808 trialT trialW ∧
    ∀ i, 8*(1.1808-trialW i) ≤ 4*(1.5904-trialT i*(1-trialT i)) := by
  have ht : Antitone trialT := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [trialT,Fin.succ,Fin.castSucc]
  refine ⟨⟨ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals first
    | rw [sum_axes]; norm_num [trialW]
    | intro i; fin_cases i <;> norm_num [trialW,trialT]
    | norm_num [trialT]

theorem trial_003 :
    let d := Real.sqrt (0.6864)
    Seven 1 2 (-2) 0.56 d 0.4 ∧ eighthBound 1 2 0.56 ∧
      (1.5904:ℝ)+4*0.56^2*(3*|(0.4:ℝ)|-2*(0.6864)) ≤ 2 ∧
      NinthData 1 2 0.56 0.4 1.5904 1.1808 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 = -0.0086231016138439 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (0.6864)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = 0.6864 := Real.sq_sqrt (by norm_num)
  have hm : 0.8 ≤ d := by nlinarith only [hd,hs]
  have hc : |(-2:ℝ)| ≤ 3*0.56*d^2+5.59*d^3 := by
    rw [show d^3=d^2*d by ring,hs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hm]
  dsimp only
  generalize he : Real.sqrt (0.6864) = v
  unfold d at hd hs hc
  rw [he] at hd hs hc
  refine ⟨⟨⟨?_,hd,?_,?_,?_,hc,?_,?_⟩,?_,?_⟩,?_,?_,
    ⟨⟨trialT,trialW,trial_axis.1,trial_axis.2.1⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [seventhBound,eighthBound,hs,max_def,Benchmark.a,Benchmark.b]

end MAAT.Cone
