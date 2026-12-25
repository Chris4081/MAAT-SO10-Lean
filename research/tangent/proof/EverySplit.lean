import OuterPair

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

theorem match_cell {C A : Tile} {i j : Orb} (e : C.card = 2)
    (b : hits A C ≠ 1) (p : i ∈ C) (q : j ∈ C) : i ∈ A ↔ j ∈ A := by
  have t : hits A C ≤ 2 := (card_le_card inter_subset_right).trans e.le
  have u (k : Orb) (v : k ∈ C) (a : k ∈ A) : C ⊆ A := by
    have h : 0 < hits A C := card_pos.mpr ⟨k,mem_inter.mpr ⟨a,v⟩⟩
    exact filled e (by omega)
  exact ⟨fun h => u _ p h q, fun h => u _ q h p⟩

/-- All twins on the large core stay twins on every blade without a singleton to the core. -/
theorem rigidity (x : Input) (n : N x = 1) (w : 1 < W x) (l : ¬ Meet x 1)
    (A : Tile) (a : Clean (Single.supp x) A) {i j : Orb} (t : Twins x i j) :
    i ∈ A ↔ j ∈ A := by
  obtain ⟨g⟩ := grid_exists x n w
  have cov (i : Orb) : ∃ Z ∈ Single.supp x, i ∈ Z := by
    obtain ⟨Z,h,m⟩ := cover_large x n w i
    exact ⟨Z,(Single.on _ _).mpr h,m⟩
  have f := Single.four x
  have o := no_one x l
  obtain ⟨p,q,r,s,d⟩ := locked g f o cov A a
  obtain ⟨u,v,b,c⟩ := collision f o g.h g.k g.eq g.ne g.nv
  have h (Z : Tile) (e : Z ∈ Single.supp x) := t Z ((Single.on _ _).mp e)
  by_cases ik : i ∈ g.X ∪ g.Y
  · have il : i ∈ g.U ∪ g.V := g.eq ▸ ik
    rcases mem_union.mp ik with X|Y <;> rcases mem_union.mp il with U|V
    · exact match_cell u p (mem_inter.mpr ⟨X,U⟩)
        (mem_inter.mpr ⟨(h _ g.h.1).mp X,(h _ g.k.1).mp U⟩)
    · exact match_cell v q (mem_inter.mpr ⟨X,V⟩)
        (mem_inter.mpr ⟨(h _ g.h.1).mp X,(h _ g.k.2.1).mp V⟩)
    · exact match_cell b r (mem_inter.mpr ⟨Y,U⟩)
        (mem_inter.mpr ⟨(h _ g.h.2.1).mp Y,(h _ g.k.1).mp U⟩)
    · exact match_cell c s (mem_inter.mpr ⟨Y,V⟩)
        (mem_inter.mpr ⟨(h _ g.h.2.1).mp Y,(h _ g.k.2.1).mp V⟩)
  apply match_cell (outer_two g f) d (mem_compl.mpr ik)
  exact mem_compl.mpr (by simpa only [mem_union,←h _ g.h.1,←h _ g.h.2.1] using ik)

theorem witness (x : Input) (n : N x = 1) (w : 1 < W x) (l : ¬ Meet x 1)
    (f : Equiv.Perm Orb) (p : ToPair.paired x f) (k : Fin 210)
    (bad : ¬ ∀ i, member f i k) :
    ∃ B, load x B ≠ 0 ∧ ((numbering k).val ∩ B).card = 1 := by
  by_contra! h
  apply bad
  intro i
  apply rigidity x n w l _ ⟨(numbering k).property,fun X e => h _ ((Single.on _ _).mp e)⟩
  exact fun Z hz => p Z hz i

end LinearF
#check LinearF.match_cell
#print axioms LinearF.match_cell
#check LinearF.rigidity
#print axioms LinearF.rigidity
#check LinearF.witness
#print axioms LinearF.witness
