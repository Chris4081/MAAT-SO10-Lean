import SingleGraph
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

variable {T : Family} {A B D K X Y U V : Blade} {a b : Orb}

structure Seed (T : Family) (D : Blade) (a b : Orb) : Prop where
  d : D.card = 3
  l : a ∉ D
  r : b ∉ D
  ne : a ≠ b
  first : insert a D ∈ T
  second : insert b D ∈ T

theorem seed (f : Four T) (x : X ∈ T) (y : Y ∈ T) (c : (X ∩ Y).card = 3) :
    ∃ D a b, Seed T D a b := by
  let D := X ∩ Y
  obtain ⟨a,u⟩ := Finset.card_eq_one.mp (show (X \ D).card = 1 by
    rw [Finset.card_sdiff_of_subset (show D ⊆ X from Finset.inter_subset_left),f X x,c])
  obtain ⟨b,v⟩ := Finset.card_eq_one.mp (show (Y \ D).card = 1 by
    rw [Finset.card_sdiff_of_subset (show D ⊆ Y from Finset.inter_subset_right),f Y y,c])
  have ha := Finset.mem_sdiff.mp (show a ∈ X \ D by simp [u])
  have hb := Finset.mem_sdiff.mp (show b ∈ Y \ D by simp [v])
  have A : insert a D = X := by
    simpa only [u,Finset.singleton_union] using Finset.sdiff_union_of_subset
      (show D ⊆ X from Finset.inter_subset_left)
  have B : insert b D = Y := by
    simpa only [v,Finset.singleton_union] using Finset.sdiff_union_of_subset
      (show D ⊆ Y from Finset.inter_subset_right)
  exact ⟨D,a,b,c,ha.2,hb.2,fun e => ha.2 (Finset.mem_inter.mpr ⟨ha.1,e.symm ▸ hb.1⟩),
    A.symm ▸ x,B.symm ▸ y⟩

theorem count_extra (D X : Blade) (a : Orb) (ha : a ∉ D) :
    (insert a D ∩ X).card = (D ∩ X).card + if a ∈ X then 1 else 0 := by
  by_cases e : a ∈ X
  · have h : insert a D ∩ X = insert a (D ∩ X) := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_insert]
      by_cases k : i = a <;> simp [k,e]
    rw [h,Finset.card_insert_of_notMem (by simp [ha]),if_pos e]
  have h : insert a D ∩ X = D ∩ X := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_insert]
    by_cases k : i = a <;> simp [k,e]
  rw [h,if_neg e,add_zero]

theorem together (f : Four T) (o : NoOne T) (s : Seed T D a b) (x : X ∈ T)
    (u : (insert a D ∩ X).card ≠ 3) (v : (insert b D ∩ X).card ≠ 3) :
    (a ∈ X ↔ b ∈ X) ∧ (a ∈ X → (D ∩ X).card = 1) := by
  have p := o _ s.first X x
  have q := o _ s.second X x
  have l := count_extra D X a s.l
  have r := count_extra D X b s.r
  have k : (D ∩ X).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans s.d.le
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · rw [if_pos ha] at l
    have c := Finset.card_le_card (show insert b (insert a (D ∩ X)) ⊆ X from
      Finset.insert_subset hb (Finset.insert_subset ha Finset.inter_subset_right))
    rw [Finset.card_insert_of_notMem (by simp [s.ne.symm,s.r]),
      Finset.card_insert_of_notMem (by simp [s.l]),f X x] at c
    exact ⟨iff_of_true ha hb,fun _ => by omega⟩
  · rw [if_pos ha] at l
    rw [if_neg hb] at r
    omega
  · rw [if_neg ha] at l
    rw [if_pos hb] at r
    omega
  · exact ⟨iff_of_false ha hb,fun u => (ha u).elim⟩

theorem contained (f : Four T) (o : NoOne T) (s : Seed T D a b)
    (e : Ed T X Y) (g : Ed T U V) (w : X ∪ Y = U ∪ V)
    (h : (X ∩ U).card = 2 ∧ (X ∩ V).card = 2 ∧ (Y ∩ U).card = 2 ∧ (Y ∩ V).card = 2) :
    a ∈ X ∪ Y := by
  have fx := no_three f o e g w h.1 h.2.1 s.first
  have fy := no_three f o (flip e) g ((Finset.union_comm _ _).trans w) h.2.2.1 h.2.2.2 s.first
  have px := together f o s e.1 fx (no_three f o e g w h.1 h.2.1 s.second)
  have py := together f o s e.2.1 fy (no_three f o (flip e) g
    ((Finset.union_comm _ _).trans w) h.2.2.1 h.2.2.2 s.second)
  by_contra ht
  have ha : a ∉ X ∧ a ∉ Y := by simpa using ht
  have hb : b ∉ X ∪ Y := by simp [←px.1,←py.1,ha]
  have c := size10 (insert b (insert a (D ∪ (X ∪ Y))))
  rw [Finset.card_insert_of_notMem (by simp [s.r,s.ne.symm,hb]),
    Finset.card_insert_of_notMem (by simp [s.l,ht])] at c
  have t := Finset.card_union_add_card_inter D (X ∪ Y)
  rw [whole f e,s.d,split_hits D e.2.2] at t
  have u := o _ s.first X e.1
  have v := o _ s.first Y e.2.1
  rw [count_extra D X a s.l,if_neg ha.1] at fx u
  rw [count_extra D Y a s.l,if_neg ha.2] at fy v
  have d : (D ∩ X).card + (D ∩ Y).card ≤ 3 := by
    rw [←split_hits D e.2.2];exact (Finset.card_le_card Finset.inter_subset_left).trans s.d.le
  omega

end Single
#check Single.seed
#print axioms Single.seed
#check Single.count_extra
#print axioms Single.count_extra
#check Single.together
#print axioms Single.together
#check Single.contained
#print axioms Single.contained
