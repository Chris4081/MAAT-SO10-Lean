import ProjectionCompatibility.Pairs
namespace FullPf
open Matrix Equiv Finset
noncomputable section
variable {K E M : Type*} [Field K] {r : ℕ}

lemma repeated (X : Matrix (Rows r) (E × Bool) K) (f : Fin r → E)
    (hf : ¬Function.Injective f) : det (pick X f) = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,h,ne⟩ := hf
  apply det_zero_of_column_eq (show (i,false) ≠ (j,false) by simp [ne])
  intro k
  simp [pick,h]

variable [LinearOrder E]

def minor (X : Matrix (Rows r) (E × Bool) K) (S : Finset E) : K :=
  if h : S.card = r then det (pick X (S.orderEmbOfFin h)) else 0

lemma fiber_order {S : Finset E} (hs : S.card=r) (f : Fin r → E)
    (h : univ.image f = S) :
    ∃ σ : Perm (Fin r), S.orderEmbOfFin hs ∘ σ = f := by
  have hi : Function.Injective f := by
    suffices h : Set.InjOn f Set.univ from fun _ _ he => h (Set.mem_univ _) (Set.mem_univ _) he
    rw [← Finset.coe_univ (α := Fin r)]
    apply card_image_iff.mp
    simp [h,hs]
  have hx (i : Fin r) : ∃ j, S.orderEmbOfFin hs j = f i := by
    change f i ∈ Set.range (S.orderEmbOfFin hs)
    rw [range_orderEmbOfFin]
    exact show f i ∈ S by rw [← h]; exact mem_image_of_mem f (mem_univ _)
  choose g hg using hx
  have hinj : Function.Injective g := by
    intro i j he; apply hi; rw [← hg i,← hg j,he]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj),funext hg⟩

variable [Fintype E]

lemma per_subset (d : E → K) (X : Matrix (Rows r) (E × Bool) K)
    (S : Finset E) (hs : S.card=r) :
    (∑ f : Fin r → E with univ.image f = S, (∏ i, d (f i))*det (pick X f)) =
      (r.factorial : K) * ((∏ e ∈ S, d e)*minor X S) := by
  let a := S.orderEmbOfFin hs
  have ha : univ.image a = S := image_orderEmbOfFin_univ S hs
  have he : (∏ e ∈ S, d e) = ∏ i, d (a i) := by
    conv_lhs => rw [← ha,prod_image a.injective.injOn]
  have hc : (r.factorial:K)*((∏ e ∈ S, d e)*minor X S) =
      ∑ _σ : Perm (Fin r), (∏ e ∈ S, d e)*minor X S := by
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [hc]
  symm
  apply sum_bij (fun (σ : Perm (Fin r)) _ => a ∘ σ)
  · intro σ _
    rw [mem_filter,← image_image]
    have hh : univ.image σ = univ := by ext i; simp only [mem_image,mem_univ,true_and,iff_true]; exact σ.surjective i
    rw [hh]; exact ⟨mem_univ _,ha⟩
  · intro σ _ ρ _ h
    exact Equiv.ext (fun i => a.injective (congrFun h i))
  · intro f hf
    obtain ⟨σ,hσ⟩ := fiber_order hs f (mem_filter.mp hf).2
    exact ⟨σ,mem_univ _,hσ⟩
  · intro σ _
    rw [he,permute_pairs,minor,dif_pos hs]
    congr 1
    exact (Equiv.prod_comp σ (fun i => d (a i))).symm

theorem pf_minors [CharZero K] (d : E → K) (X : Matrix (Rows r) (E × Bool) K) :
    pf (skew d X) = ∑ S ∈ univ.powersetCard r, (∏ i ∈ S, d i) * minor X S := by
  let T := (univ : Finset E).powersetCard r
  let q (f : Fin r → E) := (∏ i, d (f i))*det (pick X f)
  have he (f : Fin r → E) : q f = ∑ S ∈ T, if univ.image f = S then q f else 0 := by
    by_cases h : Function.Injective f
    · have hmem : univ.image f ∈ T := mem_powersetCard.mpr
        ⟨subset_univ _,by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]⟩
      simp [hmem]
    · simp [q,repeated X f h]
  rw [pf_skew]
  change (r.factorial:K)⁻¹ * ∑ f, q f = _
  rw [sum_congr rfl (fun f _ => he f),sum_comm,mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [← sum_filter]
  unfold q
  rw [per_subset _ _ _ (mem_powersetCard.mp hs).2,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne')]

theorem gram_minors [CharZero K] [Fintype M] (d : E → K)
    (V : Matrix M (E × Bool) K) (F : Matrix (Rows r) M K) :
    pf (F * skew d V * Fᵀ) =
    ∑ S ∈ univ.powersetCard r, (∏ i ∈ S, d i) * minor (F * V) S := by
  rw [pullback,pf_minors]

theorem pf_square [CharZero K] (d : Fin r → K) (X : Matrix (Rows r) (Rows r) K) :
    pf (skew d X) = (∏ i, d i) * X.det := by
  have hc : (univ : Finset (Fin r)).card = r := Fintype.card_fin r
  have hu : (univ : Finset (Fin r)).powersetCard r = {univ} := by
    conv_lhs => arg 1; rw [← hc]
    exact powersetCard_self _
  rw [pf_minors,hu,sum_singleton,minor,dif_pos hc]
  let a := (univ : Finset (Fin r)).orderEmbOfFin hc
  let σ := Equiv.ofBijective a (Finite.injective_iff_bijective.mp a.injective)
  exact congrArg ((∏ i, d i) * ·) (permute_pairs X id σ)
end
end FullPf
