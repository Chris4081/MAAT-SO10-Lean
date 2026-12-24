import FermionGeometry.DeleteBlocks16
noncomputable section
namespace TopMap16
open Fock16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000
abbrev Target := EuclideanSpace ℂ (Fin 6 × Fin 6)
abbrev Ext := H (Fin 6)
def L : Ext →ₗ[ℂ] Target where
  toFun X := WithLp.toLp 2 fun p =>
    if p.1<p.2 then (put p.1 (put p.2 X)) Finset.univ else 0
  map_add' X Y := by ext p : 1; simp; split <;> simp
  map_smul' c X := by ext p : 1; simp

theorem L_apply (X : Ext) (i j : Fin 6) :
    L X (i,j) = if i<j then (put i (put j X)) Finset.univ else 0 := rfl

def top (X : H (Fin 10)) : Target := WithLp.toLp 2 fun p =>
  if p.1<p.2 then coeff X (last p.1) (last p.2) else 0
def K (M CC : Target) : ℝ := ‖⟪M,CC⟫_ℂ‖ / ‖M‖

theorem top_norm (X : H (Fin 10)) : ‖top X‖^2 = mn X := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,mn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i<j <;> simp [top,h]

theorem sg_norm (i : Fin 6) (s : Finset (Fin 6)) : ‖sg i s‖ = 1 := by
  have p := congrArg (fun z => ‖z‖) (sg_sq i s)
  simp only [norm_mul,norm_one] at p
  nlinarith only [p,norm_nonneg (sg i s)]

theorem coord_norm (X : Ext) (i j : Fin 6) (lt : i < j) :
    ‖L X (i,j)‖ = ‖X ({i,j}ᶜ)‖ := by
  have e : ((Finset.univ.erase i).erase j) = ({i,j}ᶜ : Finset (Fin 6)) := by
    ext x; simp [and_comm]
  rw [L_apply,if_pos lt,put_at,if_pos (Finset.mem_univ _),put_at,
    if_pos (Finset.mem_erase.mpr ⟨Ne.symm lt.ne,Finset.mem_univ _⟩),
    e,norm_mul,norm_mul,sg_norm,sg_norm,one_mul,one_mul]

private def omitted (p : Fin 6 × Fin 6) : Finset (Fin 6) := {p.1,p.2}ᶜ
private def upper : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p => p.1<p.2
private lemma upper_injective : Set.InjOn omitted (↑upper) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
  have lt1 : a<b := (Finset.mem_filter.mp hab).2
  have lt2 : c<d := (Finset.mem_filter.mp hcd).2
  have e : ({a,b} : Finset (Fin 6)) = {c,d} := by
    simpa [omitted] using congrArg (fun s => sᶜ) eq
  have ha : a ∈ ({c,d} : Finset (Fin 6)) := by rw [← e]; simp
  have hb : b ∈ ({c,d} : Finset (Fin 6)) := by rw [← e]; simp
  simp at ha hb
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem L_bound (X : Ext) : ‖L X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have p : ∑ i, ‖L X i‖^2 = ∑ s ∈ upper.image omitted, ‖X s‖^2 := by
    rw [Finset.sum_image upper_injective,upper,Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a,b⟩ _
    by_cases h : a<b
    · rw [if_pos h,coord_norm X _ _ h]
      rfl
    · simp [L_apply,h]
  rw [p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem adj_bound (M : Target) : ‖LinearMap.adjoint L M‖ ≤ ‖M‖ := by
  let v := LinearMap.adjoint L M
  have h : ‖⟪v,v⟫_ℂ‖ ≤ ‖M‖*‖v‖ := by
    rw [show v = LinearMap.adjoint L M from rfl,LinearMap.adjoint_inner_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (L_bound _) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at h
  change ‖(‖v‖:ℂ)‖^2 ≤ _ at h
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),_root_.sq] at h
  change ‖v‖ ≤ ‖M‖
  rcases (norm_nonneg v).eq_or_lt with hz|hp
  · rw [← hz]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h hp

theorem normalized (M : Target) :
    ∃ h : Ext, ‖h‖=1 ∧ ∀ X, ‖⟪M,L X⟫_ℂ‖ ≤ ‖M‖ * ‖⟪h,X⟫_ℂ‖ := by
  let v := LinearMap.adjoint L M
  by_cases hv : v=0
  · refine ⟨EuclideanSpace.single ∅ (1:ℂ),by rw [EuclideanSpace.norm_single,norm_one],?_⟩
    intro X
    rw [←LinearMap.adjoint_inner_left,show LinearMap.adjoint L M=0 from hv,inner_zero_left,norm_zero]
    positivity
  have ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let h := (‖v‖:ℂ)⁻¹ • v
  have unit : ‖h‖=1 := by
    rw [show h=(‖v‖:ℂ)⁻¹ • v from rfl,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ ne]
  have repr : LinearMap.adjoint L M = (‖v‖:ℂ) • h := by
    unfold h
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast ne),one_smul]
  refine ⟨h,unit,fun X => ?_⟩
  rw [←LinearMap.adjoint_inner_left,repr,inner_smul_left,norm_mul,
    RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (adj_bound M) (norm_nonneg _)

theorem joint (M CC : Target) (E BF : Ext) (a : ℂ)
    (h : M = (2*a) • L E + (2:ℂ) • L BF + CC) :
    ∃ v : Ext, ‖v‖=1 ∧ ‖M‖ ≤ 2*‖a‖*‖⟪v,E⟫_ℂ‖+2*‖⟪v,BF⟫_ℂ‖+K M CC := by
  obtain ⟨v,hu,est⟩ := normalized M
  refine ⟨v,hu,?_⟩
  rcases (norm_nonneg M).eq_or_lt with z|p
  · rw [← z]; unfold K; positivity
  have h1 : ‖M‖^2 ≤ 2*‖a‖*‖⟪M,L E⟫_ℂ‖ + 2*‖⟪M,L BF⟫_ℂ‖ + ‖⟪M,CC⟫_ℂ‖ := by
    have d := congrArg (fun X => ⟪M,X⟫_ℂ) h
    dsimp only at d
    rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right] at d
    have g : ‖M‖^2 = ‖⟪M,M⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow]
      change _ = ‖(‖M‖:ℂ)‖^2
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [g,d]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    apply (norm_add_le _ _).trans
    simp
  have h2 : K M CC * ‖M‖ = ‖⟪M,CC⟫_ℂ‖ := div_mul_cancel₀ _ p.ne'
  apply le_of_mul_le_mul_right _ p
  linarith only [h1,h2,est BF,mul_le_mul_of_nonneg_left (est E) (norm_nonneg a)]

end TopMap16
