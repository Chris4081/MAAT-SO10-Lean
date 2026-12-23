import ProjectionCompatibility.Distance
namespace PCT.Profil
open Real Set

theorem curve (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => sin x * cos x^(k+1))
      (cos t^k*(1-((k:ℝ)+2)*(sin t)^2)) t := by
  convert (hasDerivAt_sin t).mul ((hasDerivAt_cos t).fun_pow (k+1)) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ (cos t) k]
  linear_combination -(cos t)^k * sin_sq_add_cos_sq t

theorem curve_rate (k : ℕ) (t : ℝ) :
    (cos t^k*(1-((k:ℝ)+2)*(sin t)^2))^2 = rate k ((sin t)^2) := by
  rw [rate, mul_pow,← pow_mul,mul_comm k,pow_mul,cos_sq']

theorem curve_param (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (π/2))
    (hu : (sin t)^2 ≤ tip k) :
    arcsin (coord k (sin t*cos t^(k+1))) = t := by
  have hh : (sin t*cos t^(k+1))^2 = psi k ((sin t)^2) := by
    rw [psi,mul_pow,← pow_mul,mul_comm (k+1),pow_mul,cos_sq']
  have hi : (sin t)^2 ∈ Icc 0 (tip k) := ⟨sq_nonneg _,hu⟩
  have hpos : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hy : (sin t*cos t^(k+1))^2 ∈ Icc 0 (psi k (tip k)) := by
    refine ⟨sq_nonneg _,?_⟩
    rw [hh]
    exact (psi_mono k).monotoneOn hi ⟨(tip_bounds k).1.le,le_rfl⟩ hu
  obtain ⟨h1,h2⟩ := branch_valid hy
  rw [coord,(psi_mono k).injOn h1 hi (h2.trans hh),sqrt_sq hpos,
    arcsin_sin (by linarith [ht.1,pi_pos]) ht.2]

theorem overlap_formula {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    cos (arcsin √u - arcsin √v) = √(u*v)+√((1-u)*(1-v)) := by
  rw [cos_sub,cos_arcsin,cos_arcsin,
    sin_arcsin (by linarith [sqrt_nonneg u]) (sqrt_le_one.mpr hu.2),
    sin_arcsin (by linarith [sqrt_nonneg v]) (sqrt_le_one.mpr hv.2),
    sq_sqrt hu.1,sq_sqrt hv.1,sqrt_mul hu.1,sqrt_mul (sub_nonneg.mpr hu.2),add_comm]

theorem quartic (w : ℝ) :
    27*(4*w/(3+w^2)^2)^2=16*(w^2/(3+w^2))*(1-w^2/(3+w^2))^3 := by
  have h : 0 < 3+w^2 := by positivity
  field_simp
  ring

theorem band_identity {u : ℝ} (hu : u ≤ 1/4) :
    (1-u)^2*(1-4*u)^2 + (10-33*u+40*u^2-16*u^3)/(1-u)^3 * (u*(1-u)^3) = 1 := by
  have hh : 0 < 1-u := by linarith
  field_simp
  ring

theorem band_decreasing {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1/4) (hlt : u < v) :
    (10-33*v+40*v^2-16*v^3)/(1-v)^3 < (10-33*u+40*u^2-16*u^3)/(1-u)^3 := by
  let f (z : ℝ) := (10-33*z+40*z^2-16*z^3)/(1-z)^3
  have hh : StrictAntiOn f (Icc 0 (1/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; exact pow_ne_zero _ (by linarith [hx.2] : 1-x ≠ 0)
    rw [interior_Icc]
    intro x hx
    have hp : 0 < 1-x := by linarith [hx.2]
    have hder : HasDerivAt f (-((2*x-3)*(4*x-1))/(1-x)^4) x := by
      unfold f
      convert (((((hasDerivAt_id' x).const_mul 33).const_sub 10).add
        (((hasDerivAt_id' x).fun_pow 2).const_mul 40)).sub
        (((hasDerivAt_id' x).fun_pow 3).const_mul 16)).div
        (((hasDerivAt_id' x).const_sub 1).fun_pow 3) (pow_ne_zero _ hp.ne') using 1
      norm_num
      field_simp
      ring
    rw [hder.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos_of_neg_of_neg
      (by linarith [hx.2]) (by linarith [hx.2]))) (by positivity)
  exact hh ⟨hu,hlt.le.trans hv⟩ ⟨hu.trans hlt.le,hv⟩ hlt
end PCT.Profil
