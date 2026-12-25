import ParityRest
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

abbrev Blade := Finset Orb
abbrev Family := Finset Blade
def Four (T : Family) := ∀ X ∈ T, X.card = 4
def NoOne (T : Family) := ∀ X ∈ T, ∀ Y ∈ T, (X ∩ Y).card ≠ 1
def Ed (T : Family) (X Y : Blade) := X ∈ T ∧ Y ∈ T ∧ Disjoint X Y
def edges (T : Family) := (T ×ˢ T).filter (fun e => Disjoint e.1 e.2)
def out (e : Blade × Blade) := e.1 ∪ e.2
def Free (T : Family) :=
  ∀ X Y U V, Ed T X Y → Ed T U V → X ∪ Y = U ∪ V → X = U ∨ X = V

variable {T : Family} {A B X Y U V : Blade}

theorem mem (X Y : Blade) : (X,Y) ∈ edges T ↔ Ed T X Y := by
  simp [edges,Ed,and_assoc]

theorem flip (e : Ed T X Y) : Ed T Y X := ⟨e.2.1,e.1,e.2.2.symm⟩

theorem size10 (S : Blade) : S.card ≤ 10 := Finset.card_le_univ _

theorem whole (f : Four T) (e : Ed T X Y) : (X ∪ Y).card = 8 := by
  rw [Finset.card_union_of_disjoint e.2.2,f X e.1,f Y e.2.1]

theorem split_hits (A : Blade) (h : Disjoint X Y) :
    (A ∩ (X ∪ Y)).card = (A ∩ X).card + (A ∩ Y).card := by
  rw [Finset.inter_union_distrib_left,Finset.card_union_of_disjoint]
  exact h.mono Finset.inter_subset_right Finset.inter_subset_right

theorem same_right (e : Ed T X Y) (g : Ed T X V) (w : X ∪ Y = X ∪ V) : Y = V := by
  have a := Finset.disjoint_left.mp e.2.2
  have b := Finset.disjoint_left.mp g.2.2
  ext i
  have h := Finset.ext_iff.mp w i
  simp only [Finset.mem_union] at h
  by_cases t : i ∈ X
  · exact iff_of_false (a t) (b t)
  tauto

theorem split_even (f : Four T) (o : NoOne T) (e : Ed T X Y) (g : Ed T U V)
    (w : X ∪ Y = U ∪ V) (l : X ≠ U) (r : X ≠ V) :
    (X ∩ U).card = 2 ∧ (X ∩ V).card = 2 := by
  have t := split_hits X g.2.2
  rw [←w,Finset.inter_eq_left.mpr Finset.subset_union_left,f X e.1] at t
  have ne (Z : Blade) (hz : Z ∈ T) (d : X ≠ Z) : (X ∩ Z).card ≠ 4 := by
    intro k
    have a : X ∩ Z = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [k,f X e.1])
    exact d (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp a) (by rw [f Z hz,f X e.1]))
  have a := ne U g.1 l
  have b := ne V g.2.1 r
  have c := o X e.1 U g.1
  have d := o X e.1 V g.2.1
  omega

theorem collision (f : Four T) (o : NoOne T) (e : Ed T X Y) (g : Ed T U V)
    (w : X ∪ Y = U ∪ V) (l : X ≠ U) (r : X ≠ V) :
    (X ∩ U).card = 2 ∧ (X ∩ V).card = 2 ∧ (Y ∩ U).card = 2 ∧ (Y ∩ V).card = 2 := by
  have h := split_even f o e g w l r
  have a := split_hits U e.2.2
  have b := split_hits V e.2.2
  rw [w,Finset.inter_eq_left.mpr Finset.subset_union_left,f U g.1,
    Finset.inter_comm U X,Finset.inter_comm U Y] at a
  rw [w,Finset.inter_eq_left.mpr Finset.subset_union_right,f V g.2.1,
    Finset.inter_comm V X,Finset.inter_comm V Y] at b
  omega

theorem no_three (f : Four T) (o : NoOne T) (e : Ed T X Y) (g : Ed T U V)
    (w : X ∪ Y = U ∪ V) (c : (X ∩ U).card = 2) (d : (X ∩ V).card = 2)
    (a : A ∈ T) : (A ∩ X).card ≠ 3 := by
  intro h
  have l := split_hits A e.2.2
  have b : (A ∩ (X ∪ Y)).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (f A a).le
  have k := o A a Y e.2.1
  have t := split_hits A g.2.2
  rw [←w] at t
  have p := o A a U g.1
  have q := o A a V g.2.1
  have small (Z : Blade) (zero : (A ∩ Z).card = 0)
      (W : Blade) (eq : X ∪ Y = W ∪ Z) (cw : (X ∩ W).card = 2) : False := by
    have sub : A ∩ X ⊆ X ∩ W := by
      intro i hi
      obtain ⟨ia,ix⟩ := Finset.mem_inter.mp hi
      refine Finset.mem_inter.mpr ⟨ix,?_⟩
      have uu : i ∈ W ∪ Z := eq ▸ (show i ∈ X ∪ Y from Finset.mem_union_left _ ix)
      exact (Finset.mem_union.mp uu).resolve_right (fun iz =>
        (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨ia,iz⟩⟩)) zero)
    have z := Finset.card_le_card sub
    omega
  rcases (show (A ∩ U).card = 0 ∨ (A ∩ V).card = 0 by omega) with hu|hv
  · exact small U hu V (w.trans (Finset.union_comm _ _)) d
  exact small V hv U w c

end Single
#check Single.mem
#print axioms Single.mem
#check Single.flip
#print axioms Single.flip
#check Single.size10
#print axioms Single.size10
#check Single.whole
#print axioms Single.whole
#check Single.split_hits
#print axioms Single.split_hits
#check Single.same_right
#print axioms Single.same_right
#check Single.split_even
#print axioms Single.split_even
#check Single.collision
#print axioms Single.collision
#check Single.no_three
#print axioms Single.no_three
