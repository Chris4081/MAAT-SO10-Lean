import TwinBase
import SupportRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open scoped symmDiff

/-- Finite symmetric differences of occupied determinants. -/
def Word (x : Input) (A : Finset Orb) :=
  ∀ C : Finset Orb → Prop, C ∅ →
    (∀ B D, C B → load x D ≠ 0 → C (B ∆ D)) → C A

theorem word_empty (x : Input) : Word x ∅ := fun _ h _ => h

theorem word_flip (x : Input) {B D : Finset Orb} (hb : Word x B) (hd : load x D ≠ 0) :
    Word x (B ∆ D) := fun C h f => f B D (hb C h f) hd

theorem word_gen (x : Input) {A : Finset Orb} (ha : load x A ≠ 0) : Word x A := by
  have a := word_flip x (word_empty x) ha
  rwa [show (∅ : Finset Orb) ∆ A = A by ext i; simp [Finset.mem_symmDiff]] at a

theorem word_add (x : Input) {A B : Finset Orb} (ha : Word x A) (hb : Word x B) :
    Word x (A ∆ B) := by
  apply hb (fun C => Word x (A ∆ C))
  · simpa only [show A ∆ (∅ : Finset Orb) = A by ext i; simp [Finset.mem_symmDiff]] using ha
  intro C D hc hd
  rw [←symmDiff_assoc]
  exact word_flip x hc hd

theorem card_xor (A B : Finset Orb) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have d : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr
    (fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1)
  have e := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at e
  rw [show A ∆ B = (A \ B) ∪ (B \ A) from rfl,Finset.card_union_of_disjoint d]
  have f := Finset.card_sdiff_add_card_inter A B
  omega

theorem orthogonal (x : Input) (ev : EvenSupport x) {A D : Finset Orb}
    (ha : Word x A) (hd : load x D ≠ 0) : (A ∩ D).card % 2 = 0 := by
  apply ha (fun B => (B ∩ D).card % 2 = 0)
  · simp
  intro B F hb hf
  have e : (B ∆ F) ∩ D = (B ∩ D) ∆ (F ∩ D) := by
    ext i
    simp only [Finset.mem_symmDiff,Finset.mem_inter]
    tauto
  rw [e]
  have a := card_xor (B ∩ D) (F ∩ D)
  have b := ev F D hf hd
  omega

theorem fourth (x : Input) (ev : EvenSupport x) {A : Finset Orb}
    (ha : Word x A) : A.card % 4 = 0 := by
  have step : Word x A ∧ A.card % 4 = 0 := by
    apply ha (fun B => Word x B ∧ B.card % 4 = 0)
    · exact ⟨word_empty x,by simp⟩
    rintro B D ⟨hb,hc⟩ hd
    refine ⟨word_flip x hb hd,?_⟩
    have d : D.card = 4 := by by_contra ne;exact hd (load_grade x D ne)
    have a := card_xor B D
    have h := orthogonal x ev hb hd
    omega
  exact step.2

end Rest
#check Rest.word_empty
#print axioms Rest.word_empty
#check Rest.word_flip
#print axioms Rest.word_flip
#check Rest.word_gen
#print axioms Rest.word_gen
#check Rest.word_add
#print axioms Rest.word_add
#check Rest.card_xor
#print axioms Rest.card_xor
#check Rest.orthogonal
#print axioms Rest.orthogonal
#check Rest.fourth
#print axioms Rest.fourth
