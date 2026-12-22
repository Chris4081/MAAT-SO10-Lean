import MAATSO10
open MAAT MAAT.Benchmark

namespace Review

theorem point_energy (k : ℝ) :
    Vhat 1 a b 3 k (XC 1 b) = 3*a + (72/7)*k - 12*b/Real.sqrt 14 := by
  have sq : (Real.sqrt 14)^2 = 14 := Real.sq_sqrt (by norm_num)
  have nn : 0 < Real.sqrt 14 := by positivity
  have h : C (XC 1 b)^2 = 72/7 := by
    rw [XC,if_neg (by norm_num [b]),C_scale,phi_data.2.1,mul_pow,← pow_mul,
        div_pow,show 3*2 = 2*3 by decide,pow_mul (Real.sqrt 14),sq]
    norm_num
  rw [Vhat,cayley_value,h,abs_of_pos (by norm_num [b] : 0 < b)]
  ring

theorem decimal_failure :
    (0.0217352 : ℝ) < 0.02173521 ∧ Vhat 1 a b 3 0.02173521 (XC 1 b) < 0 := by
  refine ⟨by norm_num,?_⟩
  rw [point_energy,sub_neg,lt_div_iff₀ (by positivity)]
  have hs : Real.sqrt 14 < 3.741657387 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold a b
  linarith only [hs]

theorem point_vs_ray :
    0 < Vhat 1 a b 3 0.022 (XC 1 b) ∧
    Vhat 1 a b 3 0.022 ((-0.258 : ℝ) • phi) < 0 := by
  constructor
  · rw [point_energy,sub_pos,div_lt_iff₀ (by positivity)]
    have hs : 3.7416 < Real.sqrt 14 := by
      have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
      nlinarith only [sq, Real.sqrt_nonneg (14:ℝ)]
    unfold a b
    linarith only [hs]
  · simp only [Vhat,V,N_scale,P_scale,C_scale,phi_data.1,phi_data.2.1,phi_data.2.2.2]
    norm_num [a,b]

theorem benchmark1400 : ExactGround 1 (Vhat 1 a b 3 1400) :=
  Twelve.constant (by norm_num)

#check Review.point_energy
#check Review.decimal_failure
#check Review.point_vs_ray
#check Review.benchmark1400
#print axioms Review.point_energy
#print axioms Review.decimal_failure
#print axioms Review.point_vs_ray
#print axioms Review.benchmark1400
end Review
