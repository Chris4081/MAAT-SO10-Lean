import Holes.SmallDesign
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! An odd-dimensional skew two-form has a null axis. -/
noncomputable section
namespace ParticleHole.Low
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem hs_two (x : H ι) (hx : grade 2 x) (hu : ‖x‖^2 = 1) (u : V ι)
    (huv : ‖u‖ = 1) (a b : ℝ) :
    (Fintype.card ι:ℝ)*a^2 + b^2 + 2*a*b + S x - 4*a - 2*b*‖lower u x‖^2 ≥ 0 := by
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

theorem null_axis (x : H ι) (hx : grade 2 x) (odd : Odd (Fintype.card ι)) :
    ∃ u : V ι, ‖u‖=1 ∧ lower u x = 0 := by
  let M : Matrix ι ι ℂ := Matrix.of fun i j => take i (take j x) ∅
  have skew : M.transpose = -M := by
    ext i j
    change take j (take i x) ∅ = - take i (take j x) ∅
    rw [take_take j i]
    rfl
  have det : M.det=0 := by
    have e := Matrix.det_transpose M
    rw [skew,Matrix.det_neg,odd.neg_one_pow,neg_one_mul] at e
    linear_combination -e/2
  obtain ⟨v,ne,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  let u : V ι := WithLp.toLp 2 fun i => conj (v i)
  have non : ‖u‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro e
    apply ne
    funext i
    have q := congrArg (fun w : V ι => w i) e
    change conj (v i) = 0 at q
    simpa using congrArg (starRingEnd ℂ) q
  have a : ∑ j, v j • take j x = 0 := by
    ext s : 1
    rw [eval_sum]
    by_cases h : s.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      have q := congrFun z i
      change ∑ j, take i (take j x) ∅ * v j = 0 at q
      simp only [take_at i _ ∅,Finset.notMem_empty,if_false,sg,Finset.prod_empty,one_mul] at q
      simpa only [PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,mul_comm (v _)] using q
    simp only [take_grade _ hx _ _ h,smul_zero,PiLp.smul_apply,Finset.sum_const_zero,PiLp.zero_apply]
  refine ⟨‖u‖⁻¹ • u,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ non]
  have b (j : ι) : conj ((‖u‖⁻¹ • u) j) = (↑‖u‖:ℂ)⁻¹ * v j := by
    simp [PiLp.smul_apply,Complex.real_smul,u]
  simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,b,mul_smul,← Finset.smul_sum,a,smul_zero]

theorem odd_two (x : H ι) (hx : grade 2 x) (hu : ‖x‖^2=1)
    (odd : Odd (Fintype.card ι)) (d : 1 < Fintype.card ι) :
    1 / ((Fintype.card ι:ℝ)-1) ≤ purity1 2 x := by
  obtain ⟨u,n,z⟩ := null_axis x hx odd
  let a := (Fintype.card ι:ℝ)-1
  have pos : 0 < a := sub_pos.mpr (by exact_mod_cast d)
  have e := hs_two x hx hu u n (2/a) (-(2/a))
  rw [z,norm_zero,show (Fintype.card ι:ℝ) = a+1 by unfold a;ring] at e
  change 1/a ≤ _
  rw [purity1]
  norm_num
  have f : (a+1)*(2/a)^2 + (-(2/a))^2 + 2*(2/a)*(-(2/a)) - 4*(2/a) = -4/a := by
    field_simp
    ring
  rw [div_eq_mul_inv (-4) a] at f
  linarith only [e,f]

end ParticleHole.Low
