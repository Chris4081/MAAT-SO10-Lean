import FermionGeometry.SplitGeom16
noncomputable section
namespace Uniform16
open Fock16 Slices16 DeletionFock16 VDrop16
open Blocks16 (U B O)
set_option maxHeartbeats 5500000

theorem z_scale (J : Probe) (F : U →ₗ[ℂ] O) (C : Adapt16.Form) (P : ℝ) :
    CFFock16.z B J F ((P:ℂ) • C) = P*CFFock16.z B J F C := by
  simpa only [sub_self,Complex.ofReal_zero,zero_smul,add_zero,zero_mul,sub_zero] using
    Adapt16.z_scaled B C J F P P

theorem y_scale (C : Adapt16.Form) (E : O) (W : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (P e : ℝ) :
    CFFock16.y B C E W ≤ CFFock16.y B ((P:ℂ) • C) ((e:ℂ) • E) W +
      2*|1-P*e| * CFFock16.eta B C E := by
  let Q := CF16.ce (pair E) C
  let Q' := CF16.ce (pair ((e:ℂ) • E)) ((P:ℂ) • C)
  let vec (A : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
    WithLp.toLp 2 (fun p => A (B p.1) (B p.2))
  have norm (A : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) : Real.sqrt (CF16.sq B A) = ‖vec A‖ / Real.sqrt 2 := by
    unfold CF16.sq
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (vec A)),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    rfl
  have eq (x y : U) : Q' x y = (↑(P*e:ℝ):ℂ) * Q x y := by
    change pair ((e:ℂ) • E) ((P:ℂ) • C x y) = (↑(P*e:ℝ):ℂ) * pair E (C x y)
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul]
    ring
  have splitVec : vec ((2:ℂ) • Q + W) =
      vec ((2:ℂ) • Q' + W) + (↑(2*(1-P*e):ℝ):ℂ) • vec Q := by
    ext p : 1
    simp [vec,eq]
    ring
  change Real.sqrt (CF16.sq B ((2:ℂ) • Q + W)) ≤
    Real.sqrt (CF16.sq B ((2:ℂ) • Q' + W)) + 2*|1-P*e| * Real.sqrt (CF16.sq B Q)
  rw [norm,norm,norm,splitVec]
  have h := norm_add_le (vec ((2:ℂ) • Q' + W)) ((↑(2*(1-P*e):ℝ):ℂ) • vec Q)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

-- Any real row multipliers, including zero and sign changes.
theorem physical (X : Slices16.Field) (J : Probe) (hJ : CF16.mass B J = 1) (b P e : ℝ) :
    ∃ y' : ℝ, (b*e*r X J+P*z X J)^2+2*y'^2 ≤
        (b^2*mass first X 1+2*P^2*mass first X 2+3*mass first X 3+4*e^2*mass first X 4)^2/4 ∧
        y X ≤ y'+2*|1-P*e| * eta X := by
  have ht : CF16.skew ((P:ℂ) • Blocks16.C X) := by
    simpa only [sub_self,Complex.ofReal_zero,zero_smul,add_zero] using
      Adapt16.skew_scaled B _ (Blocks16.C_skew X) P P
  obtain ⟨Z,hC,hF,hE,hB,mb,me,del⟩ :=
    Repack16.repack X _ b e ht
  have t := VTest16.cap J hJ (fun i j => coeff Z (first i) (last j))
  rw [ZRows16.projection,ZRows16.physical] at t
  change (r Z J + z Z J)^2 ≤ vn Z at t
  have zz : z Z J = P*z X J := by
    unfold z
    rw [hC,hF,z_scale]
  rw [SplitGeom16.r_mul X Z b e hE hB,zz] at t
  have mc : mass first Z 2 = P^2 * mass first X 2 := by
    rw [Blocks16.mass_C Z,hC,Blocks16.mass_C X]
    simp only [CF16.sq,LinearMap.smul_apply,norm_smul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
    ring
  rw [YRows16.physical,hC,hF,hE,mb,mc,me,Blocks16.mass_F Z,hF,← Blocks16.mass_F X] at del
  refine ⟨_,?_,y_scale (Blocks16.C X) (row X ∅) (CFFock16.ff (Blocks16.F X)) P e⟩
  refine (add_le_add t le_rfl).trans (del.trans_eq ?_)
  ring

theorem no15A (X : Slices16.Field) (J : Probe) (hJ : CF16.mass B J = 1)
    (b : mass first X 1 = 0.1694) (c : mass first X 2 = 0.27145)
    (d : mass first X 3 = 0.1263) (e : mass first X 4 = 0.0982)
    (hr : r X J = 0.1507) (hz : z X J = 0.4079) (he : eta X = 0.14) :
    y X < 0.3286 := by
  obtain ⟨y',h,hy⟩ := physical X J hJ 0.504 0.913 0.713
  rw [b,c,d,e,hr,hz] at h
  rw [he,abs_of_pos (by norm_num : (0:ℝ)<1-0.913*0.713)] at hy
  by_contra! hge
  have ly : 0.3286-2*(1-0.913*0.713)*0.14 ≤ y' := by linarith only [hy,hge]
  have sy := pow_le_pow_left₀ (by norm_num) ly 2
  exact High15.reject_a.2.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left sy
    (by norm_num : (0:ℝ) ≤ 2))).trans h)

end Uniform16
