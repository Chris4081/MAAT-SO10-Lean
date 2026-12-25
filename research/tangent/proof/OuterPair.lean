import FourCells

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

variable {T : Family} (g : Grid T)

theorem outer_two (f : Single.Four T) : ((g.X ∪ g.Y)ᶜ).card = 2 := by
  rw [card_compl,whole f g.h];rfl

theorem side (a b c d t : ℕ) (h : a+b+c+d+t = 4) (p : 0 < t) (u : t ≤ 2)
    (v : (a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ t ≠ 1) ∨
      (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ t = 0)) :
    t = 2 ∧ (a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2) := by omega

theorem filled {Z C : Tile} (c : C.card = 2) (z : hits Z C = 2) : C ⊆ Z :=
  inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by rw [c]; exact z.ge))

theorem close_edge (A Z K C : Tile) (z : Z.card = 4) (o : hits A Z ≠ 1)
    (h : K.card = 2) (p : hits Z K = 2) (k : hits A K = 0)
    (d : Disjoint K C) (c : C.card = 2) (q : hits Z C = 2) : hits A C ≠ 1 := by
  have e : K ∪ C = Z := eq_of_subset_of_card_le (union_subset (filled h p) (filled c q))
    (by rw [card_union_of_disjoint d,h,c,z])
  rw [←e, hits,split_hits _ d,show (A ∩ K).card = 0 from k,zero_add] at o
  exact o

theorem locked (f : Single.Four T) (o : NoOne T)
    (cov : ∀ i : Orb, ∃ Z ∈ T, i ∈ Z) (A : Tile) (a : Clean T A) :
    hits A (g.X ∩ g.U) ≠ 1 ∧ hits A (g.X ∩ g.V) ≠ 1 ∧
    hits A (g.Y ∩ g.U) ≠ 1 ∧ hits A (g.Y ∩ g.V) ≠ 1 ∧ hits A (g.X ∪ g.Y)ᶜ ≠ 1 := by
  rcases (pattern g f o A a).2 with done | ⟨p,q,r,s,t⟩
  · exact done
  have e := outer_two g f
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((g.X ∪ g.Y)ᶜ).card by omega)
  obtain ⟨Z,hz,iz⟩ := cov i
  have h := pattern g f o Z ⟨f _ hz,o _ hz⟩
  obtain ⟨j,l⟩ := side _ _ _ _ _ h.1 (card_pos.mpr ⟨i,mem_inter.mpr ⟨iz,hi⟩⟩)
    ((card_le_card inter_subset_right).trans e.le) h.2
  obtain ⟨u,v,w,b⟩ := collision f o g.h g.k g.eq g.ne g.nv
  have m : Disjoint (g.X ∪ g.Y)ᶜ g.X := disjoint_compl_left.mono_right subset_union_left
  have n : Disjoint (g.X ∪ g.Y)ᶜ g.Y := disjoint_compl_left.mono_right subset_union_right
  exfalso
  rcases l with l|l|l|l
  · exact close_edge A Z _ _ (f _ hz) (a.2 Z hz) e j t (m.mono_right inter_subset_left) u l p
  · exact close_edge A Z _ _ (f _ hz) (a.2 Z hz) e j t (m.mono_right inter_subset_left) v l q
  · exact close_edge A Z _ _ (f _ hz) (a.2 Z hz) e j t (n.mono_right inter_subset_left) w l r
  · exact close_edge A Z _ _ (f _ hz) (a.2 Z hz) e j t (n.mono_right inter_subset_left) b l s

end LinearF
#check LinearF.outer_two
#print axioms LinearF.outer_two
#check LinearF.side
#print axioms LinearF.side
#check LinearF.filled
#print axioms LinearF.filled
#check LinearF.close_edge
#print axioms LinearF.close_edge
#check LinearF.locked
#print axioms LinearF.locked
