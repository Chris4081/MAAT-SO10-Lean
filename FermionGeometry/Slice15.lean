import FermionGeometry.Master15
noncomputable section
namespace High15
set_option maxHeartbeats 5500000
def slice (K L : ℝ) := bound 0.33465 0.1694 0.27145 0.1263 0.0982 K L
theorem slice_bound {L K : ℝ} (lo : 0.5 ≤ L) :
    slice K L ≤ 1.221578 + 17859/5429 * (K^2 - 0.27145^2) := by
  unfold slice bound I top be fc cap
  norm_num [max_def]
  linarith only [lo,sq_nonneg (L-0.5)]

variable {K L m r z y η p₂ : ℝ}
variable (data : Data 0.33465 0.1694 0.27145 0.1263 0.0982 K L m r z y η)
variable (score : 972*p₂ = 58+27*(m^2+(r+z)^2+y^2))
include data score
theorem fixed (kn : 0 ≤ K) (kc : K ≤ 0.27145) :
    972*p₂ ≤ 90.982606 := by
  have b := slice_bound (K:=K) data.lo
  unfold slice at b
  linarith only [master data,score,b,pow_le_pow_left₀ kn kc 2]

theorem forced (kn : 0 ≤ K) (big : 91 ≤ 972*p₂) :
    1.00132*0.27145 < K := by
  have b := slice_bound (K:=K) data.lo
  unfold slice at b
  by_contra! h
  linarith only [master data,score,b,pow_le_pow_left₀ kn h 2,big]

end High15
