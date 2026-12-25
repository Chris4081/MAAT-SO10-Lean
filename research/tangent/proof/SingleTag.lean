import SingleSum
import SingleCover
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

variable {T : Family} {A B D K X Y U V : Blade} {a b : Orb}

theorem block (f : Four T) (o : NoOne T) (s : Seed T D a b)
    (e : Ed T X Y) (g : Ed T U V) (w : X ∪ Y = U ∪ V)
    (h : (X ∩ U).card = 2 ∧ (X ∩ V).card = 2 ∧ (Y ∩ U).card = 2 ∧ (Y ∩ V).card = 2)
    (k : K ∈ T) (d : Disjoint K (insert a D)) :
    ∃ Z : Blade, (Z = X ∨ Z = Y) ∧ a ∈ Z ∧ b ∈ Z ∧
       (D ∩ Z).card = 1 ∧ Disjoint K Z := by
  have dk : Disjoint K D := d.mono_right (Finset.subset_insert _ _)
  have na : a ∉ K := fun z => Finset.disjoint_left.mp d z (Finset.mem_insert_self _ _)
  have nb : b ∉ K := by
    intro z
    have r := count_extra D K b s.r
    rw [if_pos z,Finset.disjoint_iff_inter_eq_empty.mp dk.symm] at r
    exact o _ s.second _ k (by simpa using r)
  have claim (Z : Blade) (z : Z ∈ T) (l : a ∈ Z) (u : (insert a D ∩ Z).card ≠ 3)
      (v : (insert b D ∩ Z).card ≠ 3) : b ∈ Z ∧ (D ∩ Z).card = 1 ∧ Disjoint K Z := by
    obtain ⟨eq,eq'⟩ := together f o s z u v
    have rb := eq.mp l
    have h1 := eq' l
    have su : (K ∩ Z) ∪ insert b (insert a (D ∩ Z)) ⊆ Z :=
      Finset.union_subset Finset.inter_subset_right
        (Finset.insert_subset rb (Finset.insert_subset l Finset.inter_subset_right))
    have dis : Disjoint (K ∩ Z) (insert b (insert a (D ∩ Z))) := by
      refine Finset.disjoint_left.mpr fun i hi hz => ?_
      have t := (Finset.mem_inter.mp hi).1
      rcases Finset.mem_insert.mp hz with rfl|u
      · exact nb t
      rcases Finset.mem_insert.mp u with rfl|u
      · exact na t
      exact Finset.disjoint_left.mp dk t (Finset.mem_inter.mp u).1
    have c := Finset.card_le_card su
    rw [Finset.card_union_of_disjoint dis,Finset.card_insert_of_notMem (by simp [s.ne.symm,s.r]),
      Finset.card_insert_of_notMem (by simp [s.l]),h1,f Z z] at c
    have q := o K k Z z
    exact ⟨rb,h1,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))⟩
  rcases Finset.mem_union.mp (contained f o s e g w h) with l|r
  · exact ⟨X,Or.inl rfl,l,claim X e.1 l (no_three f o e g w h.1 h.2.1 s.first)
      (no_three f o e g w h.1 h.2.1 s.second)⟩
  have u (A : Blade) (ha : A ∈ T) := no_three f o (flip e) g ((Finset.union_comm _ _).trans w) h.2.2.1 h.2.2.2 ha
  exact ⟨Y,Or.inr rfl,r,claim Y e.2.1 r (u _ s.first) (u _ s.second)⟩

theorem separate (f : Four T) (o : NoOne T) (s : Seed T D a b)
    (k : K ∈ T) (d : Disjoint K (insert a D)) : Free T := by
  intro X Y U V e g w
  by_contra hh
  have h := not_or.mp hh
  have c := collision f o e g w h.1 h.2
  obtain ⟨Z,hz,_,_,z,dz⟩ := block f o s e g w c k d
  have r : (U ∩ X).card = 2 ∧ (U ∩ Y).card = 2 ∧ (V ∩ X).card = 2 ∧ (V ∩ Y).card = 2 := by
    simpa only [Finset.inter_comm U,Finset.inter_comm V] using
      And.intro c.1 (And.intro c.2.2.1 (And.intro c.2.1 c.2.2.2))
  obtain ⟨L,hl,_,_,l,dl⟩ := block f o s g e w.symm r k d
  have q : (Z ∩ L).card = 2 ∧ Z.card = 4 ∧ L.card = 4 := by
    rcases hz with he|he <;> rcases hl with hg|hg <;> subst Z <;> subst L <;>
      simp only [c.1,c.2.1,c.2.2.1,c.2.2.2,f X e.1,f Y e.2.1,f U g.1,f V g.2.1,and_self]
  have p := Finset.card_union_add_card_inter Z L
  have dk : Disjoint K D := d.mono_right (Finset.subset_insert _ _)
  have u := size10 (K ∪ (D ∪ (Z ∪ L)))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
    ⟨dk,Finset.disjoint_union_right.mpr ⟨dz,dl⟩⟩),f K k] at u
  have t := Finset.card_union_add_card_inter D (Z ∪ L)
  rw [s.d, Finset.inter_union_distrib_left] at t
  have v := Finset.card_union_le (D ∩ Z) (D ∩ L)
  omega

theorem spans (f : Four T) (o : NoOne T) (s : Seed T D a b)
    (nf : ¬Free T) (e : Ed T X Y) : insert a D ⊆ X ∪ Y := by
  have lower (Z : Blade) (z : Z ∈ T) : 2 ≤ (insert a D ∩ Z).card := by
    have ne := o _ s.first _ z
    have nn : (insert a D ∩ Z).card ≠ 0 := fun h =>
      nf (separate f o s z (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)).symm)
    omega
  have i := lower X e.1
  have j := lower Y e.2.1
  apply Finset.inter_eq_left.mp
  apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
  rw [split_hits _ e.2.2,f _ s.first]
  omega

theorem colored (x : Input) (n : N x = 1) (o : NoOne (supp x))
    (s : Seed (supp x) D a b) (nf : ¬Free (supp x)) : squareSum x ≤ 1 := by
  let L := insert a (insert b D)
  have d : L.card = 5 := by
    rw [show L = insert a (insert b D) from rfl,Finset.card_insert_of_notMem (by simp [s.l,s.ne]),
      Finset.card_insert_of_notMem s.r,s.d]
  have both (X Y : Blade) (e : Ed (supp x) X Y) : L ⊆ X ∪ Y := by
    have l := spans (four x) o s nf e
    have r := spans (four x) o (show Seed (supp x) D b a from
      ⟨s.d,s.r,s.l,s.ne.symm,s.second,s.first⟩) nf e
    exact Finset.insert_subset (l (Finset.mem_insert_self _ _)) r
  have hit (X Y : Blade) (e : Ed (supp x) X Y) : L ∩ X = L \ Y := by
    ext i
    rw [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,Finset.disjoint_left.mp e.2.2 h.2⟩,fun h =>
      ⟨h.1,(Finset.mem_union.mp (both X Y e h.1)).resolve_right h.2⟩⟩
  apply tagged x n (fun X => L ∩ X) (fun Y => L \ Y) hit
  intro X Y U V e g w eq
  by_contra h
  have ne : X ≠ V := by
    intro t
    subst V
    have a1 : L ∩ X = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      exact Finset.disjoint_left.mp g.2.2 (Finset.mem_inter.mp (eq ▸ hi : i ∈ L ∩ U)).2
        (Finset.mem_inter.mp hi).2
    have b1 := split_hits L g.2.2
    rw [Finset.inter_eq_left.mpr (both _ _ g),←eq,a1,d] at b1
    simp at b1
  have c := collision (four x) o e g w h ne
  have eq2 : L ∩ Y = L ∩ V := by
    rw [hit Y X (flip e),hit V U (flip g),←Finset.sdiff_inter_self_left,eq,
      Finset.sdiff_inter_self_left]
  have p : (L ∩ X).card ≤ (X ∩ U).card := Finset.card_le_card
    (Finset.subset_inter Finset.inter_subset_right (by rw [eq]; exact Finset.inter_subset_right))
  have q : (L ∩ Y).card ≤ (Y ∩ V).card := Finset.card_le_card
    (Finset.subset_inter Finset.inter_subset_right (by rw [eq2]; exact Finset.inter_subset_right))
  have v := split_hits L e.2.2
  rw [Finset.inter_eq_left.mpr (both X Y e),d] at v
  omega

end Single
#check Single.block
#print axioms Single.block
#check Single.separate
#print axioms Single.separate
#check Single.spans
#print axioms Single.spans
#check Single.colored
#print axioms Single.colored
