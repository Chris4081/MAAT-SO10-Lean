import ProjectionCompatibility.Form
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M N : Type*} [Field K] [Fintype M] {r : ℕ}

lemma flip (D : Matrix M M K) (hD : Dᵀ = -D) (F H : Matrix N M K) :
    (F * D * Hᵀ)ᵀ = -(H * D * Fᵀ) := by
  rw [transpose_mul,transpose_mul,transpose_transpose,hD,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

lemma skew_diag [CharZero K] (B : Matrix N N K) (h : Bᵀ = -B) (i : N) : B i i = 0 := by
  have he : B i i = -(B i i) := congrArg (fun A : Matrix N N K => A i i) h
  have h2 : (2:K) * B i i = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma replace_outside [DecidableEq N] (D : Matrix M M K)
    (F : Matrix N M K) (i : N) (v : M → K) (a b : N) (hb : b ≠ i) :
    (F.updateRow i v * D * (F.updateRow i v)ᵀ) a b =
    if a = i then ((v ᵥ* D) ᵥ* Fᵀ) b else (F * D * Fᵀ) a b := by
  rw [updateRow_mul]
  by_cases ha : a = i
  · simp [mul_apply,updateRow_apply,ha,hb,vecMul,dotProduct]
  · simp [mul_apply,updateRow_apply,ha,hb]

theorem replace_eq [CharZero K] {D : Matrix M M K} (hD : Dᵀ = -D)
    (F : Matrix (Rows r) M K) (i : Rows r) (v w : M → K)
    (h : v ᵥ* D ᵥ* Fᵀ = w ᵥ* D ᵥ* Fᵀ) :
    g D (F.updateRow i v) = g D (F.updateRow i w) := by
  unfold g
  congr 1
  let B (x : M → K) := F.updateRow i x * D * (F.updateRow i x)ᵀ
  have hsk (x) : (B x)ᵀ = -(B x) := flip _ hD _ _
  have aux (a b : Rows r) (hb : b ≠ i) : B v a b = B w a b := by
    unfold B
    rw [replace_outside _ _ _ _ _ _ hb,replace_outside _ _ _ _ _ _ hb,h]
  have rev (x) (a b : Rows r) : B x a b = -(B x b a) :=
    congrArg (fun A : Matrix _ _ K => A b a) (hsk x)
  ext a b
  change B v a b = B w a b
  by_cases hb : b = i
  · by_cases ha : a = i
    · subst a; subst b; rw [skew_diag _ (hsk v),skew_diag _ (hsk w)]
    · rw [rev v,rev w,aux b a ha]
  · exact aux a b hb

theorem compression_unit [CharZero K] {D : Matrix M M K} (hD : Dᵀ = -D)
    {F : Matrix (Rows r) M K} (h : g D F ≠ 0) : IsUnit (F * D * Fᵀ).det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  obtain ⟨a,ha,ha'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  apply ha
  ext i
  have hzero : (a ᵥ* F) ᵥ* D ᵥ* Fᵀ = (0 : M → K) ᵥ* D ᵥ* Fᵀ := by
    rw [vecMul_vecMul,vecMul_vecMul,zero_vecMul,zero_vecMul]
    simpa [Matrix.mul_assoc] using ha'
  have heq := replace_eq hD F i _ _ hzero
  rw [g_row_action] at heq
  have hz : g D (F.updateRow i 0) = 0 := by
    rw [← alt_apply]
    apply AlternatingMap.map_coord_zero _ i
    exact updateRow_self
  rw [hz] at heq
  exact (mul_eq_zero.mp heq).resolve_right h

theorem rank_zero [CharZero K] {D : Matrix M M K} (hD : Dᵀ = -D)
    (F : Matrix (Rows r) M K) (hr : D.rank < 2*r) : g D F = 0 := by
  by_contra hn
  have he := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (compression_unit hD hn))
  have hl := (Matrix.rank_mul_le_left (F*D) Fᵀ).trans (Matrix.rank_mul_le_right F D)
  rw [he] at hl
  simp [Rows] at hl
  omega

theorem replacement_coeff [CharZero K] {D : Matrix M M K} (hD : Dᵀ = -D)
    (F H : Matrix (Rows r) M K) (hu : IsUnit (F * D * Fᵀ).det) (i : Rows r) :
    g D (F.updateRow i (H i)) = ((F * D * Fᵀ)⁻¹ * F * D * Hᵀ) i i * g D F := by
  let B := F * D * Fᵀ
  let A := (B⁻¹ * F * D * Hᵀ)ᵀ
  have hh : B * Aᵀ = F * D * Hᵀ := by
    unfold A
    rw [transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_nonsing_inv B hu,Matrix.one_mul]
  have hA : A * B = H * D * Fᵀ := by
    apply neg_injective
    have hsk : Bᵀ = -B := flip _ hD _ _
    have ht := congrArg Matrix.transpose hh
    rw [transpose_mul,transpose_transpose,hsk,Matrix.mul_neg,flip D hD] at ht
    exact ht
  have hh' : H i ᵥ* D ᵥ* Fᵀ = (A i ᵥ* F) ᵥ* D ᵥ* Fᵀ := by
    change (H * D * Fᵀ) i = (A * F * D * Fᵀ) i
    rw [← hA]
    unfold B
    simp only [Matrix.mul_assoc]
  rw [replace_eq hD F i _ _ hh',g_row_action]
  rfl
end

section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}

theorem trace_formula {D : Matrix M M K} (hD : Dᵀ = -D)
    (F H : Matrix (Rows r) M K) (hu : IsUnit (F * D * Fᵀ).det) :
    rowDer D F H = g D F * Matrix.trace ((F * D * Fᵀ)⁻¹ * F * D * Hᵀ) := by
  rw [row_formula]
  simp_rw [replacement_coeff hD F H hu,← sum_mul]
  rw [mul_comm]
  rfl

end
end FullPf
