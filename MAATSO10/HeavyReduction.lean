import MAATSO10.SymmetryFamily
/-! Exact static minimization of the heavy field, with an explicit remainder. -/
noncomputable section
namespace MAAT.Heavy
variable {v a b l M g k : ℝ}
set_option maxHeartbeats 1300000

def best (M g k : ℝ) (x : Four) : Four :=
  (g/M) • (U x - (k*C x/(2*(M^2+k*N x))) • x)

def reduced (v a b l M g k : ℝ) (x : Four) : ℝ :=
  V v a b l x + k*g^2/(8*(M^2+k*N x)) * (C x)^2

lemma denom (hM : 0 < M) (hk : 0 ≤ k) (x : Four) : 0 < M^2+k*N x :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hk (nn x))

theorem square (hM : 0 < M) (hk : 0 ≤ k) (x w : Four) :
    energy v a b l M g k (x,w + best M g k x) = reduced v a b l M g k x +
      M^2 * N w / 2 + k * (dot x w)^2 / 2 := by
  let t := k*C x/(2*(M^2+k*N x))
  have e : M • (w + best M g k x) - g • U x = M • w - (g*t) • x := by
    rw [best,smul_add,smul_smul,mul_div_cancel₀ _ hM.ne',smul_sub,smul_smul]
    change M • w + (g • U x - (g*t) • x) - g • U x = _
    abel
  have d := denom hM hk x
  simp only [energy,e]
  rw [dot_comm x (w + best M g k x)]
  simp only [n_sub,N_scale,dot_smul,dot_right,dot_add,best,dot_sub,
    dot_comm x w,U_euler,dot_self,reduced,t]
  field_simp
  ring

theorem lower (hM : 0 < M) (hk : 0 ≤ k) (x y : Four) :
    reduced v a b l M g k x ≤ energy v a b l M g k (x,y) := by
  have e := square (v:=v) (a:=a) (b:=b) (l:=l) (g:=g) hM hk x (y-best M g k x)
  rw [sub_add_cancel] at e
  rw [e]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (sq_nonneg _) (nn _)) (by norm_num)))
    (div_nonneg (mul_nonneg hk (sq_nonneg _)) (by norm_num))

lemma u_orbit {x : Four} (h : Orbit v x) : U x = 0 := by
  apply dot_test
  intro y
  rw [U_derivative,orbit_dc h]
  simp [dot]

lemma energy_orbit {x : Four} (hx : Orbit v x) (y : Four) :
    energy v a b l M g k (x,y) = M^2 * N y/2 + k*(dot x y)^2/2 := by
  obtain ⟨hn,hc,hp⟩ := on_orbit hx
  simp [energy,V,hn,hc,hp,u_orbit hx,N_scale]

lemma zero_reference (v a b l M g k : ℝ) :
    energy v a b l M g k (X₀ v,0) = 0 := by
  rw [energy_orbit (reference_mem v)]
  simp [dot]

def trial : Four := (-(4:ℝ)/15) • phi

theorem low_benchmark :
    energy 1 0.08355109347883612 0.14786264428575807 3 6 3 (1/2)
      (trial,(1/2:ℝ) • U trial) < -63/1000 := by
  have e : (6:ℝ) • ((1/2:ℝ) • U trial) = (3:ℝ) • U trial := by
    rw [smul_smul]; norm_num
  simp only [energy,e,sub_self,n0,dot_right,dot_comm trial (U trial),U_euler]
  simp only [V,trial,N_scale,C_scale,P_scale,phi_data.1,phi_data.2.1,phi_data.2.2.2]
  norm_num

end MAAT.Heavy
