import ProjectionCompatibility.Exact
import ProjectionCompatibility.Contract

/-! A linear observation which detects just the zero locus must already
retain all active row coordinates. No regularity of a decoder is assumed. -/
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M E : Type*} [RCLike K] [Fintype M] {r h : ℕ}
    [AddCommGroup E] [Module K E]

lemma detect_entry (d : Fin h → ℝ) (hd : ∀ j, 0 < d j) (hle : r ≤ h)
    (i : Rows r) (j : Rows h) (v : Rows h → K)
    (hz : ∀ U : Matrix (Rows r) (Rows h) K, g (blocks d) (U.updateRow i v) = 0) :
    v j = 0 := by
  let a := (Fin.castLEEmb hle).trans (Equiv.swap (Fin.castLE hle i.1) j.1).toEmbedding
  have ha : a i.1 = j.1 := Equiv.swap_apply_left _ _
  let f : Bool → Bool := fun b => if i.2 = j.2 then b else !b
  let e (k : Rows r) : Rows h := (a k.1, f k.2)
  have he : e i = j := by
    refine Prod.ext ha ?_
    change f i.2 = j.2
    unfold f
    cases i.2 <;> cases j.2 <;> decide
  let D : Matrix (Rows h) (Rows h) K := blocks d
  let U : Matrix (Rows r) (Rows h) K :=
    Matrix.of fun k l => if e k = l then 1 else 0
  let d' : Fin r → ℝ := fun k => if i.2 = j.2 then d (a k) else -d (a k)
  have hD : Dᵀ = -D := model_skew _ _
  have hud (k l) : (U*D) k l = D (e k) l := by
    simp [U, mul_apply, ite_mul]
  have hb : U * D * Uᵀ = blocks d' := by
    ext ⟨k,b⟩ ⟨l,c⟩
    rw [mul_apply]
    simp only [hud,transpose_apply,show ∀ x y, U x y = if e x = y then 1 else 0 from fun _ _ => rfl,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true]
    simp only [D,e,block_entry,a.injective.eq_iff]
    by_cases hbit : i.2 = j.2 <;> cases b <;> cases c <;> simp [f,d',hbit]
  have hc : coWeight K d' i ≠ 0 := by
    unfold coWeight
    refine mul_ne_zero (by split <;> simp) (prod_ne_zero_iff.mpr ?_)
    intro k _
    apply RCLike.ofReal_ne_zero.mpr
    dsimp [d']
    split <;> simp [(hd (a k)).ne']
  have hm : e (mate i) = mate j := by
    have hh : e (mate i) = mate (e i) := by
      simp only [e,mate,f]
      split <;> simp
    rw [hh,he]
  have hh := hz U
  rw [replace_dot, block_cof hD U d' hb] at hh
  have hrow : (mon (coWeight K d') * (U * D)) i =
      Pi.single j (coWeight K d' i * D (mate j) j) := by
    funext l
    rw [mon_action,hud,hm,Pi.single_apply]
    split
    · subst l; rfl
    · rename_i hne
      have off : l ≠ mate (mate j) := by simpa using hne
      have h0 : D (mate j) l = 0 := J_off (fun k => (d k : K)) _ _ off
      rw [h0,mul_zero]
  have hn : D (mate j) j ≠ 0 := by
    rcases j with ⟨k,_|_⟩ <;> simp [D,mate,block_entry,(hd k).ne']
  rw [hrow, dotProduct_single] at hh
  exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hc hn)

theorem block_detector (d : Fin h → ℝ) (hd : ∀ j, 0 < d j) (hle : r ≤ h)
    (L : Matrix (Rows r) (Rows h) K →ₗ[K] E)
    (hz : ∀ X Y, L X = L Y → g (blocks d) X = 0 → g (blocks d) Y = 0) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro H hH
  ext i j
  apply detect_entry d hd hle i j (H i)
  intro U
  let Y := U.updateRow i (H i)
  apply hz (Y-H) Y (by rw [map_sub,hH,sub_zero])
  apply g_dependent
  intro hi
  apply hi.ne_zero i
  funext k
  simp [Y,updateRow_apply]

theorem detector_dimension [Module.Finite K E] {D : Matrix M M K} (hD : Dᵀ = -D)
    (hle : 2*r ≤ D.rank) (L : Matrix (Rows r) M K →ₗ[K] E)
    (hz : ∀ X Y, L X = L Y → p D X = 0 → p D Y = 0) :
    2*r * D.rank ≤ Module.finrank K E := by
  obtain ⟨h,d,V,hn⟩ := youla D hD
  rw [hn.rank] at hle ⊢
  let B : Matrix (Rows r) (Rows h) K →ₗ[K] Matrix (Rows r) M K :=
    { toFun := fun X => X * Vᴴ
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun c X => Matrix.smul_mul c X _ }
  have hb (X) : p D (B X) = 0 ↔ g (blocks d) X = 0 := by
    change p D (X * Vᴴ) = 0 ↔ _
    rw [p_factor,g,transpose_mul,Matrix.mul_assoc X Vᴴ D,
      Matrix.mul_assoc X (Vᴴ * D),← Matrix.mul_assoc (Vᴴ * D), hn.embed,← Matrix.mul_assoc]
    simp [g]
  have hj : Function.Injective (L.comp B) :=
    block_detector d hn.pos (by omega) _ fun X Y hxy hx =>
      (hb Y).mp (hz _ _ hxy ((hb X).mpr hx))
  have hs := LinearMap.finrank_le_finrank_of_injective hj
  simpa [Module.finrank_matrix,Rows,Nat.mul_comm] using hs

theorem no_square_detector {D : Matrix M M K} (hD : Dᵀ = -D) (hr : 0 < r)
    (hh : 2*r < D.rank) (L : Matrix (Rows r) M K →ₗ[K] Matrix (Rows r) (Rows r) K) :
    ¬ (∀ X Y, L X = L Y → p D X = 0 → p D Y = 0) := by
  intro hz
  have hs := detector_dimension hD hh.le L hz
  have hl : 2*r * D.rank ≤ 2*r * (2*r) := by
    simpa [Module.finrank_matrix,Rows,Nat.mul_comm] using hs
  exact (not_lt.mpr hl) (Nat.mul_lt_mul_of_pos_left hh (by omega))

/-- The matching upper bound even recovers the polynomial itself. -/
theorem detector_sharp (D : Matrix M M K) (hD : Dᵀ = -D) (r : ℕ) :
    ∃ (s : ℕ) (d : Fin s → ℝ)
      (L : Matrix (Rows r) M K →ₗ[K] Matrix (Rows r) (Rows s) K),
      Module.finrank K (Matrix (Rows r) (Rows s) K) = 2*r * D.rank ∧
      ∀ X, g D X = g (blocks d) (L X) ∧ p D X = p (blocks d) (L X) := by
  obtain ⟨s,d,V,hn⟩ := youla D hD
  let L : Matrix (Rows r) M K →ₗ[K] Matrix (Rows r) (Rows s) K :=
    { toFun := fun X => X * V
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun c X => Matrix.smul_mul c X _ }
  refine ⟨s,d,L,?_,?_⟩
  · rw [hn.rank]
    simp [Module.finrank_matrix,Rows,Nat.mul_comm]
  intro X
  have he : g D X = g (blocks d) (X*V) := by
    rw [g,hn.eq,factor,g,transpose_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨he,by rw [p_factor,p_factor,he]; rfl⟩

end
end FullPf
