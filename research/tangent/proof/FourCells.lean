import JointGap

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

abbrev Tile := Finset Orb
structure Grid (T : Family) where
  X : Tile
  Y : Tile
  U : Tile
  V : Tile
  h : Ed T X Y
  k : Ed T U V
  eq : X ∪ Y = U ∪ V
  ne : X ≠ U
  nv : X ≠ V

theorem grid_exists (x : Input) (n : N x = 1) (w : 1 < W x) : Nonempty (Grid (Single.supp x)) := by
  by_contra e
  apply w.not_ge
  refine (Single.wedge x).trans (simple x n ?_)
  intro X Y U V h k eq
  by_contra! p
  exact e ⟨⟨X,Y,U,V,h,k,eq,p.1,p.2⟩⟩

variable {T : Family} (g : Grid T)
def hits (A C : Tile) := (A ∩ C).card
def Clean (T : Family) (A : Tile) := A.card = 4 ∧ ∀ X ∈ T, hits A X ≠ 1

theorem split_cell (A X U V : Tile) (dis : Disjoint U V) (sub : X ⊆ U ∪ V) :
    hits A X = hits A (X ∩ U) + hits A (X ∩ V) := by
  unfold hits
  rw [← inter_assoc,← inter_assoc,← split_hits _ dis,inter_eq_left.mpr
    (inter_subset_right.trans sub)]

theorem outer_count (A : Tile) (h : A.card = 4) :
    hits A g.X + hits A g.Y + hits A (g.X ∪ g.Y)ᶜ = 4 := by
  unfold hits
  rw [← split_hits _ g.h.2.2,← card_union_of_disjoint
    ((disjoint_compl_right).mono inter_subset_right inter_subset_right),←inter_union_distrib_left]
  rw [union_compl, inter_univ,h]

-- A four-set avoiding all one-point intersections is either a union of
-- cells or a transversal of the four inner cells.
theorem numbers (p q r s t : ℕ) (p2 : p ≤ 2) (q2 : q ≤ 2) (r2 : r ≤ 2) (s2 : s ≤ 2)
    (x : p+q ≠ 1) (y : r+s ≠ 1) (u : p+r ≠ 1) (v : q+s ≠ 1) (z : p+q+(r+s)+t = 4) :
    p+q+r+s+t = 4 ∧
    ((p ≠ 1 ∧ q ≠ 1 ∧ r ≠ 1 ∧ s ≠ 1 ∧ t ≠ 1) ∨
     (p = 1 ∧ q = 1 ∧ r = 1 ∧ s = 1 ∧ t = 0)) := by omega

theorem pattern (f : Single.Four T) (o : NoOne T) (A : Tile) (a : Clean T A) :
    let p := hits A (g.X ∩ g.U)
    let q := hits A (g.X ∩ g.V)
    let r := hits A (g.Y ∩ g.U)
    let s := hits A (g.Y ∩ g.V)
    let t := hits A (g.X ∪ g.Y)ᶜ
    p+q+r+s+t = 4 ∧
    ((p ≠ 1 ∧ q ≠ 1 ∧ r ≠ 1 ∧ s ≠ 1 ∧ t ≠ 1) ∨
     (p = 1 ∧ q = 1 ∧ r = 1 ∧ s = 1 ∧ t = 0)) := by
  dsimp only
  have x := split_cell A g.X g.U g.V g.k.2.2 (by rw [←g.eq];exact subset_union_left)
  have y := split_cell A g.Y g.U g.V g.k.2.2 (by rw [←g.eq];exact subset_union_right)
  have u := split_cell A g.U g.X g.Y g.h.2.2 (by rw [g.eq];exact subset_union_left)
  have v := split_cell A g.V g.X g.Y g.h.2.2 (by rw [g.eq];exact subset_union_right)
  rw [inter_comm g.U, inter_comm g.U] at u
  rw [inter_comm g.V, inter_comm g.V] at v
  have i := a.2 _ g.h.1
  have j := a.2 _ g.h.2.1
  have k := a.2 _ g.k.1
  have l := a.2 _ g.k.2.1
  have z := outer_count g A a.1
  have bound (X Y : Tile) (c : (X ∩ Y).card = 2) : hits A (X ∩ Y) ≤ 2 :=
    (card_le_card inter_subset_right).trans c.le
  obtain ⟨p,q,r,s⟩ := collision f o g.h g.k g.eq g.ne g.nv
  rw [x] at i z
  rw [y] at j z
  rw [u] at k
  rw [v] at l
  exact numbers _ _ _ _ _ (bound _ _ p) (bound _ _ q) (bound _ _ r) (bound _ _ s) i j k l z

end LinearF
#check LinearF.grid_exists
#print axioms LinearF.grid_exists
#check LinearF.split_cell
#print axioms LinearF.split_cell
#check LinearF.outer_count
#print axioms LinearF.outer_count
#check LinearF.numbers
#print axioms LinearF.numbers
#check LinearF.pattern
#print axioms LinearF.pattern
