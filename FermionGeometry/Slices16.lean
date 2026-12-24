import FermionGeometry.Grade16
import FermionGeometry.DeleteBlocks16
noncomputable section
namespace Slices16
open Fock16 DeletionFock16
set_option maxHeartbeats 5500000
abbrev Face4 := Finset (Fin 4)
abbrev Face6 := Finset (Fin 6)
abbrev Field := H (Fin 10)
def join (s : Face4) (t : Face6) : Finset (Fin 10) := s.map first ∪ t.map last
def row (X : Field) (s : Face4) : H (Fin 6) := WithLp.toLp 2 fun t => X (join s t)

theorem sep (i : Fin 4) (j : Fin 6) : first i ≠ last j := by
  change Fin.castAdd 6 i ≠ Fin.natAdd 4 j
  intro h;have hs := congrArg Fin.val h
  simp at hs
  omega

@[simp]
theorem mem₁ (i : Fin 4) (s : Face4) (t : Face6) :
    first i ∈ join s t ↔ i ∈ s := by
  simp [join,Ne.symm (sep _ _)]

@[simp]
theorem mem₂ (j : Fin 6) (s : Face4) (t : Face6) :
    last j ∈ join s t ↔ j ∈ t := by
  simp [join,sep]

theorem split (x : Fin 10) : (∃ i, first i = x) ∨ ∃ j, last j = x := by
  exact (finSumFinEquiv (m:=4) (n:=6)).surjective x |>.elim (fun p h => by
    cases p with
    | inl i => exact Or.inl ⟨i,h⟩
    | inr j => exact Or.inr ⟨j,h⟩)

def equiv : Face4 × Face6 ≃ Finset (Fin 10) where
  toFun p := join p.1 p.2
  invFun u := (Finset.univ.filter fun i => first i ∈ u, Finset.univ.filter fun j => last j ∈ u)
  left_inv := by
    rintro ⟨s,t⟩
    apply Prod.ext <;> ext x <;> simp
  right_inv := by
    intro s
    ext x
    rcases split x with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

theorem join_card (s : Face4) (t : Face6) : (join s t).card = s.card+t.card := by
  have d : Disjoint (s.map first) (t.map last) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,h⟩ := Finset.mem_map.mp hj
    exact sep x y h.symm
  rw [join,Finset.card_union_of_disjoint d,Finset.card_map,Finset.card_map]

theorem missed (s : Face4) (t : Face6) : miss first (join s t) = 4-s.card := by
  have e : (Finset.univ.filter fun i => first i ∉ join s t) = sᶜ := by ext; simp
  rw [miss,e,Finset.card_compl];simp

theorem grade_row {X : Field} (hx : grade 4 X) (s : Face4) : grade (4-s.card) (row X s) := by
  intro t ht
  change X (join s t) = 0
  exact hx _ (by rw [join_card];omega)

theorem mass_row (X : Field) (k : ℕ) :
    mass first X k = ∑ s : Face4, if 4-s.card=k then ‖row X s‖^2 else 0 := by
  unfold mass
  rw [← Equiv.sum_comp equiv,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [show ∀ t, equiv (s,t) = join s t from fun _ => rfl,missed]
  split
  · rw [EuclideanSpace.norm_sq_eq (row X s)]
    rfl
  · simp

theorem row_scaled (X : Field) (s : Face4) :
    row (scaled first X) s = (wt (4-s.card) : ℂ) • row X s := by
  ext t : 1
  change (wt (miss first (join s t)) : ℂ)*X (join s t) = (wt (4-s.card) : ℂ)*X (join s t)
  rw [missed]

end Slices16
