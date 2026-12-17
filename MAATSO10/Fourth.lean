import MAATSO10.MatrixProof

/-! A nontrivial control for the full three-jet, page 8. -/
noncomputable section
namespace MAAT

theorem C_along (v : ℝ) (Y : Four) (hy : C Y = 0) (t : ℝ) :
    C (line (X₀ v) Y t) = t^2 * row v C Y / 2 := by
  let c := 3/8 * (op Y * op Y * op (X₀ v)).trace
  have he (r : ℝ) : C (line (X₀ v) Y r) = r^2*c := by
    rw [line,cubicTaylor,← cubic_derivative,orbit_dc (reference_mem v),
      (reference_data v).2.1,hy]
    simp [c]
  have hr : row v C Y = 2*c := by
    unfold row
    simp_rw [he]
    simpa using derivative_of_four 0 0 c 0 0
  rw [hr,he]; ring

theorem C_axis (r z : ℝ) : C (line (X₀ r) y₀ z) = 0 := by
  have hc : C y₀ = 0 := congrArg (fun q => q.2.2.2.2) vAdata
  have hr := (probe_table r 0 0 0 1).1
  have eq : angular 0 0 0 1 = C := by funext x; simp [angular]
  rw [eq] at hr
  rw [C_along _ _ hc,hr]; ring

theorem blind_plane (v a b l K r z : ℝ) :
    Vhat v a b l K (line (X₀ r) y₀ z) = V v a b l (line (X₀ r) y₀ z) := by
  simp [Vhat,C_axis]

def wPlus : Four := (Real.sqrt 2)⁻¹ • ypm 1
theorem wPlus_norm : N wPlus = 1 := by
  have hn : N (ypm 1) = 2 := dirs_norm 2
  rw [wPlus,N_scale,hn,inv_pow,Real.sq_sqrt (by norm_num)]; norm_num

theorem signal (v a b l K t : ℝ) (hv : 0 < v) :
    Vhat v a b l K (line (X₀ v) wPlus t) - V v a b l (line (X₀ v) wPlus t) = 9*K*t^4 := by
  have hy : ypm 1 = integerForm vCf := by
    funext i
    simp only [ypm,line,single,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vCf]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hc : C (ypm 1) = 0 := by rw [hy]; exact congrArg (fun q => q.2.2.2.2) vCdata
  have hr := (probe_table v 0 0 0 1).2.2.1
  have eq : angular 0 0 0 1 = C := by funext x; simp [angular]
  rw [eq] at hr
  have hw : C (line (X₀ v) wPlus t) = 3*v*t^2 := by
    rw [wPlus,line,smul_smul,← line,C_along _ _ hc,hr,mul_pow,inv_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [Vhat,hw]
  field_simp
  ring

lemma deriv_power (c : ℝ) (n : ℕ) :
    deriv (fun t : ℝ => c*t^n) = fun t => c*(n:ℝ)*t^(n-1) := by
  ext t
  apply HasDerivAt.deriv
  convert ((hasDerivAt_id' t).pow n).const_mul c using 1
  ring

theorem fourth_signal (v a b l K : ℝ) (hv : 0 < v) :
    iteratedDeriv 4 (fun t : ℝ =>
      Vhat v a b l K (line (X₀ v) wPlus t) - V v a b l (line (X₀ v) wPlus t)) 0 = 216*K := by
  simp_rw [fun t => signal v a b l K t hv]
  rw [show (4:ℕ) = 3+1 by rfl,iteratedDeriv_succ,iteratedDeriv_succ,
      iteratedDeriv_succ,iteratedDeriv_one,deriv_power,deriv_power,deriv_power,deriv_power]
  norm_num; ring
end MAAT
