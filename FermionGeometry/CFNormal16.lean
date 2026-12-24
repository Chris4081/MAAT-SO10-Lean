import FermionGeometry.CFGeom16
noncomputable section
namespace CF16
open scoped InnerProductSpace
set_option maxHeartbeats 4200000
variable {U E G H K : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem normalization [Nontrivial E] (B : Basis4 U) (F : U →ₗ[ℂ] E) :
    ∃ F' : U →ₗ[ℂ] E, mass B F' = 1 ∧ F = (Real.sqrt (mass B F):ℂ) • F' := by
  let d := mass B F
  have hn : 0 ≤ d := by unfold d mass;positivity
  have ident (x : ℂ) (A : U →ₗ[ℂ] E) :
      mass B (x • A) = ‖x‖^2 * mass B A := by
    simp [mass,norm_smul,mul_pow,Finset.mul_sum]
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have aux (A : U →ₗ[ℂ] E) (h : 0 < mass B A) :
      mass B ((↑(Real.sqrt (mass B A)) : ℂ)⁻¹ • A) = 1 := by
    rw [ident,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow,
      Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  by_cases h : d=0
  · have H0 : F=0 := by
      have ha (i : Fin 4) : F (B i) = 0 := by
        have hle : ‖F (B i)‖^2 ≤ d :=
          Finset.single_le_sum (f:=fun i => ‖F (B i)‖^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ _)
        exact norm_eq_zero.mp (by nlinarith only [hle,h,sq_nonneg ‖F (B i)‖])
      ext x : 1
      conv_lhs => rw [← B.sum_repr x,map_sum]
      simp [ha]
    let A : U →ₗ[ℂ] E := (innerₛₗ ℂ (B 0)).smulRight v
    have Hpos : 0 < mass B A := by
      have hA : A (B 0) = v := by
        simp [A,inner_self_eq_norm_sq_to_K,B.orthonormal.1]
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun i => ‖A (B i)‖^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
      change 0 < ‖A (B 0)‖^2
      rw [hA]
      exact pow_pos (norm_pos_iff.mpr hv) _
    exact ⟨_,aux A Hpos,by simp [H0,mass]⟩
  refine ⟨_,aux F (lt_of_le_of_ne hn (Ne.symm h)),?_⟩
  have rn : (↑(Real.sqrt (mass B F)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h))).ne'
  rw [smul_smul,mul_inv_cancel₀ rn,one_smul]

theorem volume_scale (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E)
    (C : U →ₗ[ℂ] U →ₗ[ℂ] K) (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    (B : Basis4 U) (a : ℂ) :
    volume T (jf W J (a • F)) C B = a * volume T (jf W J F) C B := by
  have eq (x y : U) : jf W J (a • F) x y = a • jf W J F x y := by
    change W (J x) (a • F y) - W (J y) (a • F x) = a • (W (J x) (F y) - W (J y) (F x))
    rw [map_smul,map_smul,smul_sub]
  simp only [volume,eq,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

-- The two-form norm is computed from all ordered pairs with factor 1/2.
theorem triangle_sq (B : Basis4 U) (Q W : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    Real.sqrt (sq B ((2 : ℂ) • Q + W)) ≤
      Real.sqrt (sq B ((1.1661 : ℂ) • Q + W)) + 0.8339*Real.sqrt (sq B Q) := by
  let vec (A : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
    WithLp.toLp 2 (fun p => A (B p.1) (B p.2))
  have norm (A : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) : Real.sqrt (sq B A) = ‖vec A‖ / Real.sqrt 2 := by
    unfold sq
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (vec A)),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    rfl
  have splitVec : vec ((2:ℂ) • Q + W) =
      vec ((1.1661:ℂ) • Q + W) + (0.8339:ℂ) • vec Q := by
    ext p : 1
    simp [vec]
    ring
  rw [norm,norm,norm,splitVec]
  have h := norm_add_le (vec ((1.1661:ℂ) • Q + W)) ((0.8339:ℂ) • vec Q)
  rw [norm_smul,show ‖(0.8339:ℂ)‖=(0.8339:ℝ) by
    rw [show (0.8339:ℂ)=↑(0.8339:ℝ) by norm_num,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]] at h
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

end CF16
