import ProjectionCompatibility.Blocks
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r h : ℕ}

def Leading (d : Fin h → ℝ) (A : Finset (Fin h)) (t : ℝ) : Prop :=
  0 < t ∧ (∀ i ∈ A, t ≤ d i) ∧ ∀ j ∉ A, d j ≤ t

lemma choose_top (d : Fin h → ℝ) (hd : ∀ i, 0 < d i) (hr : 0 < r) (hle : r ≤ h) :
    ∃ (A : Finset (Fin h)) (t : ℝ), A.card = r ∧ Leading d A t := by
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin h)).card by simpa)
  obtain ⟨A,hA,hmax⟩ := exists_max_image (univ.powersetCard r)
    (fun s => ∑ i ∈ s, d i) ⟨B,mem_powersetCard.mpr ⟨hB,hc⟩⟩
  have he := (mem_powersetCard.mp hA).2
  obtain ⟨i,hi,hmin⟩ := exists_min_image A d (card_pos.mp (he.symm ▸ hr))
  refine ⟨A,d i,he,hd i,hmin,?_⟩
  intro j hj
  have hj' : j ∉ A.erase i := fun hx => hj (mem_of_mem_erase hx)
  have hc' : (insert j (A.erase i)).card = r := by
    rw [card_insert_of_notMem hj',card_erase_of_mem hi,he];omega
  have h := hmax _ (mem_powersetCard.mpr ⟨subset_univ _,hc'⟩)
  rw [sum_insert hj'] at h
  linarith only [h,sum_erase_add A d hi]

def Selected (D : Matrix M M K) (r : ℕ) (m : ℝ) : Prop :=
  ∃ (h : ℕ) (d : Fin h → ℝ) (V : Matrix M (Rows h) K) (A : Finset (Fin h)) (t : ℝ),
    Normal D d V ∧ A.card = r ∧ Leading d A t ∧ m = ∏ i ∈ A, d i

theorem selected_exists {D : Matrix M M K} (hD : Dᵀ = -D) (hr : 0 < r)
    (hrank : 2*r ≤ D.rank) : ∃ m, Selected D r m := by
  obtain ⟨h,d,V,hn⟩ := youla D hD
  rw [hn.rank] at hrank
  obtain ⟨A,t,he,hl⟩ := choose_top d hn.pos hr (by omega)
  exact ⟨_,h,d,V,A,t,hn,he,hl,rfl⟩

theorem Selected.pos {D : Matrix M M K} {m : ℝ} (h : Selected D r m) : 0 < m := by
  obtain ⟨_,d,V,A,_,hn,_,_,rfl⟩ := h
  exact prod_pos fun i _ => hn.pos i

def scale (D : Matrix M M K) (r : ℕ) : ℝ := by
  classical
  exact if h : ∃ m, Selected D r m then h.choose else 0

theorem scale_spec {D : Matrix M M K} (hD : Dᵀ = -D) (hr : 0 < r)
    (hrank : 2*r ≤ D.rank) : Selected D r (scale D r) := by
  have hh := selected_exists hD hr hrank
  unfold scale; rw [dif_pos hh]
  exact hh.choose_spec

theorem scale_zero {D : Matrix M M K} (hl : D.rank < 2*r) : scale D r = 0 := by
  have hn : ¬∃ m, Selected D r m := by
    rintro ⟨_,h,d,V,A,_,hf,hc,_,_⟩
    rw [hf.rank] at hl
    have hh := card_le_univ A
    rw [hc,Fintype.card_fin] at hh
    omega
  unfold scale;rw [dif_neg hn]
end
end FullPf
