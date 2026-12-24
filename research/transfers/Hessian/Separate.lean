import Hessian.Projector

/-! A commuting coordinate projector continues to select the upper
    spectral cluster after a sufficiently small perturbation.
    The estimate is rowwise and applies to all real eigenvalues. -/
noncomputable section
namespace MovingTrace
open Filter Matrix Finset
open scoped Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem separator (u : Finset ι) (t : ι → ℝ)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    ∃ c : ℝ, (∀ i ∈ u, c < t i) ∧ (∀ j ∉ u, t j < c) := by
  by_cases up : u.Nonempty
  · obtain ⟨i,hi,low⟩ := u.exists_min_image t up
    by_cases dn : uᶜ.Nonempty
    · obtain ⟨j,hj,top⟩ := uᶜ.exists_max_image t dn
      obtain ⟨c,l,h⟩ := exists_between (gap i hi j (mem_compl.mp hj))
      exact ⟨c,fun k hk => lt_of_lt_of_le h (low k hk),
        fun k hk => lt_of_le_of_lt (top k (mem_compl.mpr hk)) l⟩
    exact ⟨t i-1,fun k hk => by linarith only [low k hk],
      fun k hk => False.elim (dn ⟨k,mem_compl.mpr hk⟩)⟩
  by_cases dn : uᶜ.Nonempty
  · obtain ⟨j,_,top⟩ := uᶜ.exists_max_image t dn
    exact ⟨t j+1,fun k hk => False.elim (up ⟨k,hk⟩),
      fun k hk => by linarith only [top k (mem_compl.mpr hk)]⟩
  exact ⟨0,fun k hk => False.elim (up ⟨k,hk⟩),
    fun k hk => False.elim (dn ⟨k,mem_compl.mpr hk⟩)⟩

/-- A nonzero eigenvector locates its real eigenvalue within the
    perturbation radius at one of its nonzero coordinates. -/
theorem row_estimate (B : Mat ι) (t : ι → ℝ) (v : ι → ℂ) (l : ℝ)
    (ev : B *ᵥ v = (l:ℂ) • v) (ne : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ |l-t i| ≤ ∑ j, ‖(B-ref t) i j‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  obtain ⟨i,_,top⟩ := univ.exists_max_image (fun j => ‖v j‖) ⟨k,mem_univ k⟩
  have pos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk) (top k (mem_univ k))
  have a : ((B-ref t) *ᵥ v) i = ((l-t i : ℝ):ℂ) * v i := by
    rw [sub_mulVec,ev,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ref,
      mulVec_diagonal,Complex.ofReal_sub,sub_mul]
  have b := congrArg (fun z : ℂ => ‖z‖) a
  dsimp only at b
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at b
  refine ⟨i,norm_pos_iff.mp pos,le_of_mul_le_mul_right ?_ pos⟩
  rw [← b,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (top j (mem_univ j)) (norm_nonneg _))

/-- The gap is allowed to be arbitrarily small. The common neighborhood
    works for every eigenpair, including repeated eigenvalues. -/
theorem separate (u : Finset ι) (t : ι → ℝ) (B : ℝ → Mat ι)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i)
    (cont : ∀ i j, ContinuousAt (fun r => B r i j) 0)
    (b0 : B 0 = ref t)
    (comm : ∀ᶠ r in 𝓝 (0:ℝ), B r * proj u = proj u * B r) :
    ∃ c : ℝ, ∀ᶠ r in 𝓝 (0:ℝ), ∀ (v : ι → ℂ) (l : ℝ),
      B r *ᵥ v = (l:ℂ) • v → proj u *ᵥ v = if c < l then v else 0 := by
  obtain ⟨c,hi,lo⟩ := separator u t gap
  have rad : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, (∑ j, ‖(B r-ref t) i j‖) < |t i-c| := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun r => ∑ j, ‖(B r-ref t) i j‖) (𝓝 (0:ℝ)) (𝓝 0) := by
      have q := tendsto_finset_sum (x:=𝓝 (0:ℝ))
        (f:=fun j r => ‖(B r-ref t) i j‖) (a:=fun _ => (0:ℝ)) univ (fun j _ => by
          simpa [b0] using ((cont i j).sub continuousAt_const
            (g:=fun _ : ℝ => ref t i j)).norm.tendsto)
      simpa using q
    apply h.eventually_lt_const
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    by_cases e : i ∈ u
    · exact (hi i e).ne'
    exact (lo i e).ne
  refine ⟨c,?_⟩
  filter_upwards [comm,rad] with r cm hr
  intro v l ev
  have e : B r *ᵥ (proj u *ᵥ v) = (l:ℂ) • (proj u *ᵥ v) := by
    rw [mulVec_mulVec,cm,← mulVec_mulVec,ev,mulVec_smul]
  split
  · rename_i h
    apply sub_eq_zero.mp
    by_contra ne
    obtain ⟨i,nz,d⟩ := row_estimate _ t _ l
      (show B r *ᵥ (proj u *ᵥ v - v) = (l:ℂ) • (proj u *ᵥ v - v) by
        rw [mulVec_sub,e,ev,smul_sub]) ne
    have out : i ∉ u := fun a => nz (by simp [proj,mulVec_diagonal,a])
    have b := lt_of_le_of_lt d (hr i)
    rw [abs_of_neg (sub_neg.mpr (lo i out))] at b
    linarith only [b,le_abs_self (l-t i),h]
  · rename_i h
    by_contra ne
    obtain ⟨i,nz,d⟩ := row_estimate _ t _ l e ne
    have ins : i ∈ u := by
      by_contra a
      exact nz (by simp [proj,mulVec_diagonal,a])
    have b := lt_of_le_of_lt d (hr i)
    rw [abs_of_pos (sub_pos.mpr (hi i ins))] at b
    linarith only [b,neg_le_abs (l-t i),h]

#print axioms separate
end MovingTrace
