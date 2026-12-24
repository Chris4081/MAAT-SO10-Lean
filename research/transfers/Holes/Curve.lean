import Holes.Straight
/-! Curved part of the nine-orbital Hodge envelope. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

omit [LinearOrder ι] in
theorem vector_norm (u : V ι) : (↑(‖u‖^2):ℂ) = ∑ i, conj (u i)*u i := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  simp only [norm_cpl]

theorem projected (x : H ι) (u : V ι) :
    ∑ i, ∑ k, ⟪one x i k,conj (u i)*u k⟫_ℝ = ‖lower u x‖^2 := by
  have e : (↑(‖lower u x‖^2):ℂ) =
      ∑ i, ∑ k, u i * (conj (u k) * one x i k) := by
    rw [Complex.ofReal_pow,← show ⟪lower u x,lower u x⟫_ℂ = (↑‖lower u x‖:ℂ)^2
      from inner_self_eq_norm_sq_to_K _]
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    unfold one
    ring
  apply_fun Complex.re at e
  rw [Complex.ofReal_re,Complex.re_sum] at e
  rw [e]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem hs (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1) (u : V ι)
    (huv : ‖u‖ = 1) (a b : ℝ) :
    (Fintype.card ι:ℝ)*a^2 + b^2 + 2*a*b + S x - 8*a - 2*b*‖lower u x‖^2 ≥ 0 := by
  let f (i k : ι) := one x i k - (if i=k then (a:ℂ) else 0) - (b:ℂ)*conj (u i)*u k
  have e (i k : ι) :
      ‖f i k‖^2 = (if i=k then a^2 - 2*a*(one x i i).re + 2*a*b*‖u i‖^2 else 0) +
      b^2*‖u i‖^2*‖u k‖^2 + ‖one x i k‖^2 - 2*b*⟪one x i k,conj (u i)*u k⟫_ℝ := by
    unfold f
    by_cases h : i=k
    · subst k
      simp [Complex.sq_norm,Complex.normSq_apply]
      ring
    · simp [h,Complex.sq_norm,Complex.normSq_apply]
      ring
  have nn : (∑ i, ∑ k, ‖f i k‖^2) ≥ 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have un : ∑ i, ‖u i‖^2 = 1 := by rw [←EuclideanSpace.norm_sq_eq,huv,one_pow]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at nn
  simp only [← Finset.mul_sum,un,mul_one,trace x hx hu,projected] at nn
  unfold S
  push_cast at nn
  linarith only [nn]

theorem curved_geometry (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (d : Fintype.card ι = 9) (hn : direction x ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ W x ≤ (1-t)^2 ∧ t^2 + (4-t)^2/8 ≤ S x := by
  let z := direction x
  let u := ‖z‖⁻¹ • z
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have un : ‖u‖ = 1 := by
    rw [show u = ‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  let Y := lower u (dual x)
  have f : ⟪x,Y⟫_ℂ = (‖z‖:ℂ) := by
    simp only [Y,lower,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right]
    change ∑ k, conj (u k) * z k = _
    have c (k : ι) : conj (u k) * z k = (↑‖z‖:ℂ)⁻¹ * (conj (z k)*z k) := by
      simp only [u,PiLp.smul_apply,Complex.real_smul,map_mul,Complex.ofReal_inv,map_inv₀,
        Complex.conj_ofReal,mul_assoc]
    simp_rw [c]
    rw [← Finset.mul_sum,← vector_norm,Complex.ofReal_pow, pow_two,
      inv_mul_cancel_left₀ (by exact_mod_cast pos.ne')]
  have yy : lower u Y = 0 := by
    have e : lower u Y = -lower u Y := skew_lower _ _ _
    have q : (2:ℂ) • lower u Y = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg];exact e
    exact (smul_eq_zero.mp q).resolve_left (by norm_num)
  have yc : ‖create u Y‖^2 = ‖Y‖^2 := by simpa [yy,un] using pyth u Y
  have yx : ‖Y‖^2 = ‖create u x‖^2 := by
    have a : ⟪Y,Y⟫_ℂ = ⟪create u x,create u x⟫_ℂ := by
      have l : Y = dual (create u x) := by
        ext s : 1
        simp only [Y,lower,create,LinearMap.sum_apply,LinearMap.smul_apply,dual_take,eval_sum,
          PiLp.smul_apply,smul_eq_mul,dual_at,map_sum,map_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [l,dual_inner]
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at a
    change (↑‖Y‖:ℂ)^2 = (↑‖create u x‖:ℂ)^2 at a
    exact_mod_cast a
  have c := ac u Y
  rw [yy,map_zero,add_zero,un,Complex.ofReal_one,one_pow,one_smul] at c
  have co : ⟪create u x,create u Y⟫_ℂ = (‖z‖:ℂ) := by rw [ca,c,f]
  have cs := norm_inner_le_norm (𝕜:=ℂ) (create u x) (create u Y)
  rw [co,Complex.norm_real,Real.norm_of_nonneg pos.le] at cs
  have le := pow_le_pow_left₀ pos.le cs 2
  rw [mul_pow,yc,yx] at le
  have g := pyth u x
  rw [un,hu,one_pow,one_mul] at g
  let t := ‖lower u x‖^2
  have ge : ‖create u x‖^2 = 1-t := eq_sub_of_add_eq g
  rw [ge,←pow_two] at le
  refine ⟨t,sq_nonneg _,by linarith only [ge,sq_nonneg ‖create u x‖],le,?_⟩
  have b := hs x hx hu u un ((4-t)/8) (t-(4-t)/8)
  rw [d] at b
  norm_num only [Nat.cast_ofNat] at b
  unfold t at *
  linarith only [b]

theorem curve (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1) (d : Fintype.card ι = 9) :
    W x ≤ (5 + Real.sqrt (72*S x-128))^2/81 := by
  by_cases hn : direction x = 0
  · rw [W,hn,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨t,_,ht,w,s⟩ := curved_geometry x hx hu d hn
  have hn' : 0 ≤ 72*S x-128 := by nlinarith only [s,sq_nonneg (9*t-4)]
  have l : 4 - 9*t ≤ Real.sqrt (72*S x-128) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hn']
    linarith only [s]
  have q := pow_le_pow_left₀ (sub_nonneg.mpr ht)
    (show 1-t ≤ (5 + Real.sqrt (72*S x-128))/9 by linarith only [l]) 2
  linarith only [w,q]

#print axioms curved_geometry
#print axioms curve
end ParticleHole
