import Better.Result

/- Keep the three complex overlaps rather than replacing them by their
magnitudes before the second orbital phase choice. -/
noncomputable section
namespace Connect
open Paper16 Purity16 Orbit16 Orbit89 DeletionFock16 PairLift Better Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

theorem threeBessel (x : Input) (n : ∑ i, ‖x i‖^2 = 1) :
    2*‖bladeTerm x 0‖^2+3*‖linearBlock x‖^2+6*‖squareBlock x‖^2 ≤ 1 := by
  let L := univ.filter (fun i : Fin 10 => countLower (blade i) = 2)
  let H := univ.filter (fun i : Fin 10 => countLower (blade i) = 4)
  have a : L.card = 6 := by decide +kernel
  have b : H.card = 3 := by decide +kernel
  have cs (A : Finset (Fin 10)) :
      ‖∑ i ∈ A, bladeTerm x i‖^2 ≤ A.card * ∑ i ∈ A, ‖bladeTerm x i‖^2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
    exact sq_sum_le_card_mul_sum_sq
  have q := cs L
  have r := cs H
  rw [a,show (∑ i ∈ L, bladeTerm x i) = linearBlock x by rw [linearBlock,← sum_filter]] at q
  rw [b,show (∑ i ∈ H, bladeTerm x i) = squareBlock x by rw [squareBlock,← sum_filter]] at r
  have wt (i : Fin 10) :
      ‖bladeTerm x i‖^2 = (if i=0 then (1:ℝ)/2 else 1/18)*‖load x (blade i)‖^2 := by
    rw [bladeTerm,norm_mul,mul_pow,Complex.norm_conj,starState,loaded,at_blade,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
    congr 1
    fin_cases i <;> norm_num [EndpointAudit.vec,mul_pow]
  have area : 2*‖bladeTerm x 0‖^2 + 18*(∑ i ∈ L, ‖bladeTerm x i‖^2) +
      18*(∑ i ∈ H, ‖bladeTerm x i‖^2) = ∑ i, ‖load x (blade i)‖^2 := by
    have table : ∀ i, countLower (blade i) = (if i=0 then 0 else if i.val < 7 then 2 else 4) :=
      by decide +kernel
    have initial : 2*‖bladeTerm x 0‖^2 = ∑ i : Fin 10, if i=0 then (2:ℝ)*‖bladeTerm x i‖^2 else 0 := by simp
    rw [initial]
    simp only [L,H,sum_filter,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [wt,table]
    by_cases hz : i = 0
    · simp [hz]
    · by_cases hi : i.val < 7
      · norm_num [hz,hi]
        ring
      · norm_num [hz,hi]
        ring
  have sub : ∑ i, ‖load x (blade i)‖^2 ≤ 1 := by
    rw [← n, ← load_norm,EuclideanSpace.norm_sq_eq]
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖load x i‖^2)
      (subset_univ (univ.image blade)) (fun _ _ _ => sq_nonneg _)
    rw [sum_image PairLift.inj.injOn] at h
    exact h
  norm_num only [Nat.cast_ofNat] at q r
  linarith only [q,r,area,sub]

theorem totalOverlap (x : Input) :
    ⟪load starState,load x⟫_ℂ = bladeTerm x 0 + linearBlock x + squareBlock x := by
  have eq : Cut16.move (lowerMatrix 1) x = x := by
    apply funext
    intro i
    have t := lowerBlade 1 x (numbering i)
    rw [load_at,load_at,one_pow,one_mul,Equiv.symm_apply_apply] at t
    exact t
  simpa only [eq,one_pow,one_mul] using cycle_overlap x 1

theorem shrinkResidual (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (c : ℂ)
    {p : ℝ} (f : ⟪load starState,load x⟫_ℂ = (p:ℂ)) :
    1-p^2 ≤ ‖shrink (load x)-c • shrink (load starState)‖^2 +
      16/5*((bladeTerm x 0).re-p/2)^2 + 16/5*(bladeTerm x 0).im^2 := by
  let h := load x-c • load starState
  have sub : shrink h = shrink (load x)-c • shrink (load starState) := by
    rw [← shrink_smul]
    ext s : 1
    simp only [h,shrink_apply,PiLp.sub_apply]
    split <;> ring
  have gh : Fock16.grade 4 h := by intro s hs; simp [h,load_grade x s hs, load_grade starState s hs]
  have top : mass first h 0 = 2*‖bladeTerm x 0-c/2‖^2 := by
    have f0 : ‖load starState (blade 0)‖^2 = 1/2 := by
      have u := star_data.1.2.2.2.2.2.1
      rw [Fields16.massA (load_grade _)] at u
      change ‖load starState (Slices16.join univ ∅)‖^2 = _ at u
      rw [show Slices16.join univ ∅ = blade 0 by decide +kernel] at u
      exact u
    have p0 : bladeTerm x 0-c/2 = conj (load starState (blade 0))*h (blade 0) := by
      unfold h
      rw [bladeTerm,PiLp.sub_apply,
        PiLp.smul_apply,smul_eq_mul,mul_sub,mul_left_comm _ c,Complex.conj_mul',← Complex.ofReal_pow,f0]
      push_cast
      ring
    rw [Fields16.massA gh]
    change ‖h (Slices16.join univ ∅)‖^2 = _
    rw [show Slices16.join univ ∅ = blade 0 by decide +kernel,p0,norm_mul,mul_pow,Complex.norm_conj,f0]
    ring
  rw [← sub,shrink_norm,top]
  have r : RCLike.re ⟪load x,c • load starState⟫_ℂ = c.re*p := by
    rw [inner_smul_right,← inner_conj_symm,f]
    simp
  unfold h
  rw [norm_sub_sq (𝕜:=ℂ),r,norm_smul,mul_pow,load_norm,n,load_norm,star_data.1.1]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im]
  linarith only [sq_nonneg (5*c.re-9*p+8*(bladeTerm x 0).re),
    sq_nonneg (5*c.im+8*(bladeTerm x 0).im)]

end Connect
#check Connect.threeBessel
#print axioms Connect.threeBessel
#check Connect.totalOverlap
#print axioms Connect.totalOverlap
#check Connect.shrinkResidual
#print axioms Connect.shrinkResidual
