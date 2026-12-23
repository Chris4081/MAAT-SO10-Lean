import ProjectionCompatibility.Exact
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M I : Type*} [RCLike K] [Fintype M] [Fintype I] [DecidableEq I] {r : ℕ}

def opSq (L : (M → K) → K) (S : Set (M → K)) :=
  sSup {z | ∃ v ∈ S, sq v ≤ 1 ∧ ‖L v‖^2 = z}

def perp (U : Matrix I M K) := {v : M → K | ∀ i, v ⬝ᵥ star (U i) = 0}

lemma sq_dot (v c : M → K) : ‖v ⬝ᵥ c‖^2 ≤ sq v * sq c := by
  let a : EuclideanSpace K M := WithLp.toLp 2 (star c)
  let b : EuclideanSpace K M := WithLp.toLp 2 v
  have he : inner K a b = v ⬝ᵥ c := by simp [a,b,EuclideanSpace.inner_eq_star_dotProduct]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=K) a b) 2
  rw [he,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_comm] at h
  simpa [a,b,sq] using h

lemma op_dot {S : Set (M → K)} (c : M → K) (L : (M → K) → K)
    (hs : ∀ a : K, a • star c ∈ S) (hl : ∀ v ∈ S, L v = v ⬝ᵥ c) :
    opSq L S = sq c := by
  apply IsGreatest.csSup_eq
  constructor
  · let t := √(sq c)
    have ht : t^2 = sq c := Real.sq_sqrt (sq_nonneg' c)
    refine ⟨_,hs (t:K)⁻¹,?_,?_⟩
    · rw [sq_smul,sq_star,norm_inv,RCLike.norm_ofReal,inv_pow,sq_abs,← ht]
      by_cases h : t = 0
      · simp [h]
      field_simp; exact le_rfl
    · rw [hl _ (hs _),smul_dotProduct,← sq_cast,smul_eq_mul,norm_mul,norm_inv,
        RCLike.norm_ofReal,RCLike.norm_ofReal,mul_pow,inv_pow,sq_abs,sq_abs,← ht]
      by_cases h : t = 0
      · simp [h]
      field_simp
  · rintro _ ⟨v,hv,hv',rfl⟩
    rw [hl _ hv]
    exact (sq_dot v c).trans (mul_le_of_le_one_left (sq_nonneg' _) hv')

theorem unrestricted (c : M → K) (L : (M → K) → K) (hl : ∀ v, L v = v ⬝ᵥ c) :
    opSq L Set.univ = sq c :=
  op_dot c L (fun _ => Set.mem_univ _) (fun v _ => hl v)

omit [Fintype I] in
theorem restricted {U : Matrix I M K} (hu : U * Uᴴ = 1) (c : M → K) (z : K)
    (i : I) (hc : ∀ j, U j ⬝ᵥ c = if j=i then z else 0)
    (L : (M → K) → K) (hl : ∀ v, L v = v ⬝ᵥ c) :
    opSq L (perp U) = sq (c - z • star (U i)) := by
  apply op_dot
  · intro a j
    rw [smul_dotProduct,star_dotProduct_star,dotProduct_sub,dotProduct_smul,hc]
    change a • star ((if j=i then z else 0) - z • (U * Uᴴ) j i) = 0
    rw [hu,one_apply];split <;> simp
  · intro v hv
    rw [hl,dotProduct_sub,dotProduct_smul,hv i,smul_zero,sub_zero]

variable [DecidableEq M]
theorem alternating_split (A : (M → K) [⋀^I]→ₗ[K] K) {U : Matrix I M K}
    (hu : U * Uᴴ = 1) (i : I) :
    let L := fun v => A (U.updateRow i v)
    opSq L Set.univ = ‖A U‖^2 + opSq L (perp U) := by
  let L := fun v => A (U.updateRow i v)
  let c (j : M) := L (Pi.single j 1)
  have hl (v) : L v = v ⬝ᵥ c := by
    have hv : v = ∑ j : M, v j • (Pi.single j 1 : M → K) := by
      funext j; simp [Finset.sum_apply,Pi.single_apply]
    change A (Function.update (fun k => U k) i v) = _
    conv_lhs => rw [hv,AlternatingMap.map_update_sum]
    apply sum_congr rfl
    intro j _
    rw [AlternatingMap.map_update_smul];rfl
  have hc (j) : U j ⬝ᵥ c = if j=i then A U else 0 := by
    rw [← hl]; unfold L
    by_cases h : j=i
    · subst j;simp
    · rw [if_neg h];apply AlternatingMap.map_eq_zero_of_eq _ _ _ h;simp [h]
  change opSq L _ = _ + opSq L _
  rw [unrestricted c L hl,restricted hu c _ i hc L hl]
  have he : c ᵥ* Uᵀ = Pi.single i (A U) := by
    funext j
    change c ⬝ᵥ U j = _
    rw [dotProduct_comm,hc,Pi.single_apply]
  rw [column_pythagoras (tr_orth hu) c,he]
  have h : (Pi.single i (A U) : I → K) ᵥ* Uᵀᴴ = A U • star (U i) := by
    ext j; simp [vecMul,dotProduct,Pi.single_apply]
  rw [h];simp [sq,Pi.single_apply,apply_ite norm,ite_pow]

omit [DecidableEq M] in
theorem op_budget {D : Matrix M M K} {U : Matrix (Rows r) M K} {m : ℝ}
    (hs : Selected D r m) (hu : U * Uᴴ = 1) :
    2*‖g D U‖^2 + ∑ i, opSq (fun v => g D (U.updateRow i v)) (perp U) ≤ 2*m^2 := by
  classical
  have he (i) : opSq (fun v => g D (U.updateRow i v)) (perp U) = sq (outside D U i) :=
    restricted hu _ _ i (cof_pair D U i) _ (replace_dot D U i)
  simp_rw [he]
  exact (selected_frame hs hu).2

theorem differential_norm {D : Matrix M M K} {X : Space K r M} (h : val D X ≠ 0) (c : ℝ) :
    ‖fderiv ℝ (amp D c) X‖^2 = c^2 * mass (cof D (mat X)) := by
  rw [← grad_norm c h,gradient,LinearIsometryEquiv.norm_map]
end
end FullPf
