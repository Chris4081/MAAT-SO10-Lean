import MAATSO10.FourGrade
/-! Multiplication by a four-form on six axes is contractive.
Three fixed missing axes already suffice for this estimate. -/
noncomputable section
namespace MAAT.Fock.Cut
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail
set_option maxHeartbeats 2600000

lemma orth (X Y : Four) (i : Axis) (h : Pure X i false) :
    en (mix X Y) = en (mix X (part Y i false)) + en (mix X (part Y i true)) ∧
    N Y = N (part Y i false) + N (part Y i true) := by
  have he : part X i true = 0 := h.other
  constructor
  · simp only [en,br,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ s
    · have h0 := mix_hit X (part Y i false) hi
      have hy : Pure (part Y i false) i false := by
        intro a ha; simp [part_at,ha]
      rw [he,show part (part Y i false) i true = 0 from hy.other,mix_zero,zero_mix] at h0
      rw [mix_hit X Y hi,he,zero_mix,h.part_eq,h0]
      simp
    · have h1 := mix_miss X (part Y i true) hi
      have hy : Pure (part Y i true) i true := by
        intro a ha; simp [part_at,ha]
      rw [show part (part Y i true) i false = 0 from hy.other,mix_zero] at h1
      rw [mix_miss X Y hi,h.part_eq,h1]
      simp
  · simp only [← amp_norm,en,br,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ s <;> simp [amp_part,hi]

lemma split_product {X Y : Four} {i : Axis} (h : Pure X i false)
    (lo : ∀ Z : Four, Pure Z i false → Z = part Y i false → en (mix X Z) ≤ 4*N X*N Z)
    (hi : ∀ Z : Four, Pure Z i true → Z = part Y i true → en (mix X Z) ≤ 4*N X*N Z) :
    en (mix X Y) ≤ 4*N X*N Y := by
  rw [(orth X Y i h).1,(orth X Y i h).2,mul_add]
  exact add_le_add (lo _ (by intro a ha; simp [part_at,ha]) rfl)
    (hi _ (by intro a ha; simp [part_at,ha]) rfl)

lemma inherit_bit {X : Four} {i : Axis} {b : Bool} (h : Pure X i b) (j : Axis) (c : Bool) :
    Pure (part X j c) i b := by
  intro s hs
  simp [part_at,h s hs]

lemma zero_head {X : Four} (h : Pure X 7 false) (i : Pure X 8 false) (j : Pure X 9 false) :
    oct0 X = 0 := by
  funext s
  have aux {k : Axis} (hk : Pure X k false) (hs : k ∈ s) : oct0 X s = 0 := by
    rw [oct_hit X hs,show part X k true = 0 from hk.other,mix_zero]; rfl
  by_cases a : (7:Axis) ∈ s
  · exact aux h a
  by_cases b : (8:Axis) ∈ s
  · exact aux i b
  by_cases c : (9:Axis) ∈ s
  · exact aux j c
  exact empty_oct X s a b c

lemma product {X : Four} (h : Pure X 7 false) (i : Pure X 8 false) (j : Pure X 9 false)
    (Y : Four) : en (mix X Y) ≤ 4*N X*N Y := by
  apply split_product h
  · intro U u _
    apply split_product i
    · intro V v ev
      subst V
      have u' := inherit_bit u 8 false
      apply split_product j
      · intro Z z ez
        subst Z
        have h7 := inherit_bit u' 9 false
        have h8 := inherit_bit v 9 false
        have plus {A B : Four} {k : Axis} (ha : Pure A k false) (hb : Pure B k false) :
            Pure (A+B) k false := by intro s hs; simp [ha s hs,hb s hs]
        rw [mix,zero_head (plus h h7) (plus i h8) (plus j z),zero_head h i j,
          zero_head h7 h8 z,sub_zero,sub_zero,show en 0 = 0 from br_zero _]
        exact mul_nonneg (mul_nonneg (by norm_num) (nn _)) (nn _)
      · intro Z z ez
        subst Z
        exact missing_product (by decide : (9:Axis) ≠ 8) j z i (inherit_bit v 9 true)
    · intro V v ev
      subst V
      exact missing_product (by decide : (8:Axis) ≠ 7) i v h (inherit_bit u 8 true)
  · intro U u _
    apply split_product i
    · intro V v ev
      subst V
      exact missing_product (by decide : (7:Axis) ≠ 8) h (inherit_bit u 8 false) i v
    · intro V v ev
      subst V
      have u' := inherit_bit u 8 true
      apply split_product j
      · intro Z z ez
        subst Z
        exact missing_product (by decide : (8:Axis) ≠ 9) i (inherit_bit v 9 false) j z
      · intro Z z ez
        subst Z
        exact triple_product (by decide : (7:Axis) ≠ 8) (by decide : (7:Axis) ≠ 9)
          (by decide) h (inherit_bit u' 9 true) (inherit_bit v 9 true) z

lemma head (X : Four) : Pure (block X 0) 7 false ∧ Pure (block X 0) 8 false ∧
    Pure (block X 0) 9 false := by
  refine ⟨?_,?_,?_⟩ <;> intro s hs <;> simp at hs <;>
    simp [block,deg,hit,hs]

lemma by_head (X Y : Four) : en (mix (block X 0) Y) ≤ 4*N (block X 0)*N Y :=
  product (head X).1 (head X).2.1 (head X).2.2 Y

end MAAT.Fock.Cut
