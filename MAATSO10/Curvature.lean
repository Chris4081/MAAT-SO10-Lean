import MAATSO10.Weights
noncomputable section
namespace MAAT

theorem N_split {Z : Four} (hz : Z first = 0) (s t : ℝ) :
    N (s • unitBlade + t • Z) = s^2+t^2*N Z := by
  obtain ⟨b,hb⟩ := quad_N unitBlade Z
  have hm : (∑ i, unitBlade i * Z i) = 0 := by simp [unit_single,Pi.single_apply,hz]
  have h : N (unitBlade + Z) = N unitBlade + N Z := by
    simp only [N_coords,Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,hm]
    ring
  have h₁ := hb 1 1
  rw [one_smul,one_smul,h] at h₁
  have hz' : b = 0 := by linarith
  rw [hb,hz',unit_data.1]; ring

def cubicCurv (Z : Four) := 3/8*(op Z * op Z * A0).trace
def quartCurv (Z : Four) := 12*N Z - weight2 Z

theorem C_split (Z : Four) (s t : ℝ) :
    C (s • unitBlade + t • Z) = t^2*s*cubicCurv Z+t^3*C Z := by
  change C (X₀ s + t • Z) = _
  rw [cubicTaylor,← cubic_derivative,orbit_dc (reference_mem s),(reference_data s).2.1]
  simp only [X₀,cubicCurv,A0,op_scale,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,ContinuousLinearMap.zero_apply]; ring

theorem P_split {Z : Four} (hz : Z first = 0) :
    ∃ k : ℝ, ∀ s t : ℝ, P (s • unitBlade + t • Z) =
       s^2*t^2*quartCurv Z+s*t^3*k+t^4*P Z := by
  obtain ⟨a,b,c,h⟩ := quart_P unitBlade Z
  have helper (t : ℝ) : P (unitBlade+t • Z) = t*a+t^2*b+t^3*c+t^4*P Z := by
    simpa [unit_data.2.2] using h 1 t
  have hs : deriv (fun t : ℝ => P (unitBlade+t • Z)) 0 = 0 :=
    stationary_line (poly_smooth DegreeLE.quartic) (stationary_P unit_DZ.1 unit_data.2.2) Z
  have ha : a = 0 := by
    rw [← hs]
    symm
    apply HasDerivAt.deriv
    simp_rw [helper]
    have d := hasDerivAt_id' (0:ℝ)
    convert ((((d.mul_const a).add ((d.pow 2).mul_const b)).add
      ((d.pow 3).mul_const c)).add ((d.pow 4).mul_const (P Z))) using 1
    norm_num
  have hb : b = quartCurv Z := by
    have le := helper 1
    have ri := helper (-1)
    rw [one_smul] at le
    rw [neg_one_smul,← sub_eq_add_neg] at ri
    unfold quartCurv
    linarith only [P_second hz,le,ri,unit_data.2.2]
  refine ⟨c,fun s t => ?_⟩
  rw [h,ha,hb,unit_data.2.2]
  ring

theorem split_hessian {Z : Four} (hz : Z first = 0)
    (v a b l r : ℝ) :
    Hess (V v a b l) (X₀ v) (fun _ => r • unitBlade + Z) =
      2*v^2*(4*l*r^2 + a*quartCurv Z+b*cubicCurv Z) := by
  obtain ⟨k,hp⟩ := P_split hz
  let L := r^2+N Z
  have he : V v a b l ∘ line (X₀ v) (r • unitBlade + Z) = fun t : ℝ =>
      0 + t*0 + t^2*(v^2*(4*l*r^2+a*quartCurv Z+b*cubicCurv Z))
      + t^3*(4*l*v*r*L+a*(2*v*r*quartCurv Z+v*k)+b*v*(r*cubicCurv Z+C Z))
      + t^4*(l*L^2+a*(r^2*quartCurv Z+r*k+P Z)) := by
    funext t
    have ee : line (X₀ v) (r • unitBlade+Z) t = (v+t*r) • unitBlade + t • Z := by
      rw [line,X₀,smul_add,smul_smul,add_smul,add_assoc]
    rw [Function.comp_apply,ee,V,N_split hz,hp,C_split]
    unfold L; ring
  rw [← line_hessian (poly_smooth (DegreeLE.potential _ _ _ _)),he,derivative_of_four]
  ring

theorem curvature_floor {Z : Four} (hz : AngularOnly Z) :
    8*N Z ≤ quartCurv Z ∧ |cubicCurv Z| ≤ 3*N Z := by
  constructor
  · unfold quartCurv; linarith only [weight_bound hz]
  · unfold cubicCurv
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/8)]
    linarith only [trace_bound Z,weight_bound hz]

def minimumCurv (a b l : ℝ) := min (4*l) (8*a-3*|b|)

theorem minimum_pos {v a b l : ℝ} (h : Conditions v a b l) : 0 < minimumCurv a b l := by
  apply lt_min
  · exact mul_pos (by norm_num) h.2.2.1
  · linarith only [(div_lt_iff₀ h.2.1).mp h.2.2.2.2]

theorem reference_bound {v a b l : ℝ} (h : Conditions v a b l)
    {Z : Four} (hz : Z first = 0) (hang : AngularOnly Z)
    (r : ℝ) (hn : N (r • unitBlade + Z) = 1) :
    2*v^2 * minimumCurv a b l ≤ Hess (V v a b l) (X₀ v) (fun _ => r • unitBlade + Z) := by
  obtain ⟨hp,hc⟩ := curvature_floor hang
  have hnorm := N_split hz r 1
  rw [one_smul,hn,one_pow,one_mul] at hnorm
  have hy : 0 ≤ N Z := by rw [N_coords]; positivity
  have hbc : -(3*|b| * N Z) ≤ b*cubicCurv Z := by
    have ht := neg_abs_le (b*cubicCurv Z)
    rw [abs_mul] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hc (abs_nonneg b)]
  rw [split_hessian hz]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : minimumCurv a b l = minimumCurv a b l*r^2+minimumCurv a b l*N Z := by
    rw [← mul_add,← hnorm,mul_one]
  conv_lhs => rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (show minimumCurv a b l ≤ 4*l from min_le_left _ _) (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right
    (show minimumCurv a b l ≤ 8*a-3*|b| from min_le_right _ _) hy
  linarith only [h₁,h₂,hbc,mul_le_mul_of_nonneg_left hp h.2.1.le]
end MAAT
