import MAATSO10.Compact
noncomputable section
namespace MAAT

lemma cardPair (c d : Axis) : ({c,d} : Finset Axis).card ≤ 2 := by
  simpa only [Finset.card_singleton] using Finset.card_insert_le c ({d} : Finset Axis)

lemma strip {s u : Finset Axis} {k : ℕ} (hs : s.card = k+1) (hu : u.card ≤ k) (a : Axis) :
    insert a u = s ↔ a ∈ s ∧ u = s.erase a := by
  constructor
  · intro h
    subst s
    have hn : a ∉ u := by
      intro ha
      rw [Finset.insert_eq_of_mem ha] at hs
      omega
    exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hn).symm⟩
  · rintro ⟨ha,rfl⟩
    exact Finset.insert_erase ha

lemma count₁ (s : Finset Axis) (h : s.card = 1) :
    (∑ a : Axis, if ({a} : Finset Axis) = s then (1:ℝ) else 0) = 1 := by
  obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp h
  simp

lemma count₂ (s : Finset Axis) (h : s.card = 2) :
    (∑ a : Axis, ∑ b : Axis, if ({a,b} : Finset Axis) = s then (1:ℝ) else 0) = 2 := by
  have hh (a : Axis) : (∑ b : Axis, if ({a,b} : Finset Axis) = s then (1:ℝ) else 0) =
      if a ∈ s then 1 else 0 := by
    simp_rw [strip (k := 1) h (u := {_}) (by simp) a]
    by_cases ha : a ∈ s
    · simpa only [ha,true_and,if_true] using count₁ (s.erase a) (by rw [Finset.card_erase_of_mem ha,h])
    · simp [ha]
  simp_rw [hh]
  simp [h]

lemma count₃ (s : Finset Axis) (h : s.card = 3) :
    (∑ a : Axis, ∑ b : Axis, ∑ c : Axis, if ({a,b,c} : Finset Axis) = s then (1:ℝ) else 0) = 6 := by
  have hh (a : Axis) : (∑ b : Axis, ∑ c : Axis, if ({a,b,c} : Finset Axis) = s then (1:ℝ) else 0) =
      if a ∈ s then 2 else 0 := by
    have u (b c : Axis) := strip (k := 2) h (u := {b,c}) (cardPair _ _) a
    simp_rw [u]
    by_cases ha : a ∈ s
    · simpa only [ha,true_and,if_true] using count₂ (s.erase a) (by rw [Finset.card_erase_of_mem ha,h])
    · simp [ha]
  simp_rw [hh]
  norm_num [← Finset.sum_filter,h]

lemma count₄ (s : Finset Axis) (h : s.card = 4) :
    (∑ a : Axis, ∑ b : Axis, ∑ c : Axis, ∑ d : Axis,
      if ({a,b,c,d} : Finset Axis) = s then (1:ℝ) else 0) = 24 := by
  have hh (a : Axis) : (∑ b : Axis, ∑ c : Axis, ∑ d : Axis,
      if ({a,b,c,d} : Finset Axis) = s then (1:ℝ) else 0) = if a ∈ s then 6 else 0 := by
    have u (b c d : Axis) := strip (k := 3) h (u := {b,c,d})
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (cardPair _ _) _)) a
    simp_rw [u]
    by_cases ha : a ∈ s
    · simpa only [ha,true_and,if_true] using count₃ (s.erase a) (by rw [Finset.card_erase_of_mem ha,h])
    · simp [ha]
  simp_rw [hh]
  norm_num [← Finset.sum_filter,h]

theorem sign_unit (a b c d : Axis) (h : ({a,b,c,d} : Finset Axis).card = 4) :
    sgn4 a b c d ^ 2 = 1 := by
  have u : ({b,c,d} : Finset Axis).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (cardPair _ _) _)
  have ha : a ∉ ({b,c,d} : Finset Axis) := by
    intro ha; rw [Finset.insert_eq_of_mem ha] at h; omega
  rw [Finset.card_insert_of_notMem ha] at h
  have hb : b ∉ ({c,d} : Finset Axis) := by
    intro hb; rw [Finset.insert_eq_of_mem hb] at h
    have := cardPair c d; omega
  rw [Finset.card_insert_of_notMem hb] at h
  have hc : c ≠ d := by rintro rfl; simp at h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha hb
  simp only [sgn4,mul_pow,cmp_sq ha.1,cmp_sq ha.2.1,cmp_sq ha.2.2,cmp_sq hb.1,cmp_sq hb.2,
    cmp_sq hc,one_mul]

theorem coord_dot (x y : Four) :
    (∑ i, ∑ j, Q x i j * Q y i j) = 24 * ∑ s, x s * y s := by
  have eq (a b c d : Axis) : e x a b c d * e y a b c d =
      ∑ s : Blade, (if ({a,b,c,d} : Finset Axis) = s.val then (1:ℝ) else 0) * (x s*y s) := by
    let u : Finset Axis := {a,b,c,d}
    by_cases h : u.card = 4
    · let t : Blade := ⟨u,h⟩
      have he (s : Blade) : ({a,b,c,d} : Finset Axis) = s.val ↔ t = s :=
        ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,e,pick,
        dif_pos (show ({a,b,c,d} : Finset Axis).card = 4 from h)]
      have hs : (sgn4 a b c d : ℝ)^2 = 1 := by exact_mod_cast sign_unit a b c d h
      change _ = x t * y t
      linear_combination x t * y t * hs
    · have hne (s : Blade) : ({a,b,c,d} : Finset Axis) ≠ s.val :=
        fun he => h ((congrArg Finset.card he).trans s.property)
      simp [e,pick,show ({a,b,c,d} : Finset Axis).card ≠ 4 from h,hne]
  simp only [Q,eq]
  rw [← Fintype.sum_prod_type',Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul]
  simp only [Fintype.sum_prod_type,count₄ _ s.property]

theorem N_coords (x : Four) : N x = ∑ s, (x s)^2 := by
  simp only [N,sqNorm,pow_two,coord_dot]; ring
end MAAT
