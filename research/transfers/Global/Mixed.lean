import Affine.Raise

/-! A mixed trace bound for the three-form defect. All pairings below
    are complex inner products, conjugate-linear in their first entry. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1650000

theorem put_bessel (x y : Space) :
    (∑ j, ‖⟪put j y,x⟫_ℂ‖^2) ≤ ‖y‖^2 * ‖x‖^2 := by
  let u : V Orb := WithLp.toLp 2 fun j => ⟪put j y,x⟫_ℂ
  have a : ⟪create u y,x⟫_ℂ = ⟪u,u⟫_ℂ := by
    rw [create,LinearMap.sum_apply,sum_inner,PiLp.inner_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply,inner_smul_left,RCLike.inner_apply,mul_comm]
    rfl
  rw [show (∑ j, ‖⟪put j y,x⟫_ℂ‖^2) = ‖u‖^2 from (EuclideanSpace.norm_sq_eq u).symm]
  have h := (norm_inner_le_norm (𝕜:=ℂ) (create u y) x).trans
    (mul_le_mul_of_nonneg_right (Fock16.bound u y) (norm_nonneg x))
  rw [a,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,sq_abs,pow_two,mul_assoc] at h
  rcases (norm_nonneg u).eq_or_lt with q|q
  · rw [← q];norm_num;positivity
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left h q) 2

theorem one_particle (y : Space) (hy : grade 1 y) :
    ∃ u : V Orb, y = create u vac ∧ ‖u‖^2 = ‖y‖^2 ∧
      ∀ i j, ⟪take i y,take j y⟫_ℂ = conj (u i) * u j := by
  let u : V Orb := WithLp.toLp 2 fun j => take j y ∅
  have t (j : Orb) : take j y = u j • vac := vacuum _ (down hy j)
  have f : (∑ j, put j (take j y)) = y := by
    ext s : 1
    rw [eval_sum]
    simp only [put_take_at,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    by_cases h : s.card = 1
    · simp [h]
    · rw [hy s h,mul_zero]
  have v : ⟪vac,vac⟫_ℂ = 1 := by
    simp [vac,mono,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply,
      apply_ite (conj : ℂ → ℂ),mul_ite]
  have e (i j : Orb) : ⟪take i y,take j y⟫_ℂ = conj (u i) * u j := by
    rw [t,t,inner_smul_left,inner_smul_right,v,mul_one]
  refine ⟨u,?_,?_,e⟩
  · simpa only [create,LinearMap.sum_apply,LinearMap.smul_apply,t,map_smul] using f.symm
  have r (i : Orb) : ‖u i‖^2 = ‖take i y‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    have q := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (take i y)
    rw [e] at q
    exact (by rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self] : (↑‖u i‖:ℂ)^2 = conj (u i) * u i).trans q
  simp only [EuclideanSpace.norm_sq_eq u,r,trace_take y hy,Nat.cast_one,one_mul]

theorem kill_take (w : Form) (z : Space) (j : Orb) :
    kill w (take j z) = take j (kill w z) := by
  have a (k l : Orb) : take l (take k (take j z)) = take j (take l (take k z)) := by
    rw [take_take k j,map_neg,take_take l j,neg_neg]
  simp only [kill,dns,map_smul,map_sum,a]

theorem mixed_entry {w : Form} (hw : Alt w) (z : Space) (i j : Orb) :
    let y := kill w z
    ⟪take i (make w y),take j z⟫_ℂ =
      ⟪take i y,take j y⟫_ℂ - ⟪put j y,dn w i z⟫_ℂ := by
  have a : dn w i (take j z) = -take j (dn w i z) := by
    simp only [dns,map_sum,map_smul,← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [take_take k j,smul_neg]
  dsimp only
  rw [comm hw,inner_add_left,dual,kill_take,up,ca,← dn,a,inner_neg_right,adj j,sub_eq_add_neg]

theorem mixed_zero (u : V Orb) (y : Space) (hu : y = create u vac) (x : Space) :
    ∑ j, conj (u j) * ⟪put j y,x⟫_ℂ = 0 := by
  have n : create u y = 0 := by
    rw [hu]
    have a : (2:ℂ) • create u (create u vac) = 0 := by
      rw [two_smul,add_eq_zero_iff_eq_neg]
      exact skew u u vac
    exact (smul_eq_zero.mp a).resolve_left (by norm_num)
  rw [←inner_zero_left (𝕜:=ℂ) x,←n]
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_smul_left]

theorem square_split (u : V Orb) (T : Form)
    (zero : ∀ i, ∑ j, conj (u j) * T i j = 0) :
    (∑ i, ∑ j, (conj (u i) * u j - T i j) * (conj (u j) * u i - T j i)) =
    (↑‖u‖:ℂ)^2 * (↑‖u‖:ℂ)^2 + ∑ i, ∑ j, T i j * T j i := by
  let f (i j : Orb) := u i * (conj (u j) * T i j)
  have ex (i j : Orb) :
      (conj (u i) * u j - T i j) * (conj (u j) * u i - T j i) =
      (conj (u i) * u i) * (conj (u j) * u j) + T i j * T j i - f i j - f j i := by
    unfold f;ring
  have g : (∑ i, ∑ j, f i j) = 0 := by simp [f,← mul_sum,zero]
  have uu : ∑ i, conj (u i) * u i = (↑‖u‖:ℂ)^2 := by
    have e := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u
    rw [PiLp.inner_apply] at e
    simpa only [RCLike.inner_apply,mul_comm] using e
  simp only [ex,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f:=fun i j => f j i),g,sub_zero,sub_zero]
  simp only [← mul_sum,← sum_mul,uu]

theorem square_estimate_re (T : Form) :
    (∑ i, ∑ j, T i j*T j i).re ≤ ∑ i, ∑ j, ‖T i j‖^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (‖T i j‖^2 + ‖T j i‖^2)/2 := by
      simp only [Complex.re_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      linarith only [sq_nonneg (‖T i j‖-‖T j i‖)]
    _ = _ := by
      simp only [←sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun i j => ‖T j i‖^2)]
      ring

theorem mixed_upper {w : Form} (hw : Alt w) (z : Space) (hz : grade 3 z) :
    let y := kill w z
    let b := make w y
    (∑ i, ∑ j, ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ).re ≤
      (‖y‖^2)^2 + ‖y‖^2 * ∑ i, ‖dn w i z‖^2 := by
  let y := kill w z
  let T : Form := fun i j => ⟪put j y,dn w i z⟫_ℂ
  obtain ⟨u,hu,nu,one⟩ := one_particle y (down2 w hz)
  have a : ∀ i, ∑ j, conj (u j) * T i j = 0 := fun _ => mixed_zero u y hu _
  have b (i j : Orb) : ⟪take i (make w y),take j z⟫_ℂ =
      conj (u i)*u j - T i j := by rw [←one];exact mixed_entry hw z i j
  change (∑ i, ∑ j, ⟪take i (make w y),take j z⟫_ℂ * ⟪take j (make w y),take i z⟫_ℂ).re ≤ _
  simp only [b,square_split u T a,Complex.add_re,← Complex.ofReal_pow,
    Complex.ofReal_re,nu,← pow_two]
  exact add_le_add le_rfl ((square_estimate_re T).trans (by
    rw [mul_sum]
    exact sum_le_sum fun i _ => put_bessel _ _))

#print axioms mixed_upper
end CPair
