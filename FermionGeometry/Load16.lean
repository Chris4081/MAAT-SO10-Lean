import FermionGeometry.FockPurity16
import FermionGeometry.DeleteBlocks16
/-! Raw input coordinates are ordered lexicographically by the increasing lists of
    four occupied orbital indices, all indices starting at zero. -/
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 4200000
abbrev Blade := {s : Finset Orb // s.card = 4}
def labels (s : Blade) : Four := s.val.orderEmbOfFin s.property

theorem supp_labels (s : Blade) : supp (labels s) = s.val :=
  s.val.image_orderEmbOfFin_univ s.property

theorem lex_injective : Injective (fun s : Blade => toLex (labels s)) := by
  intro s t e
  have f : labels s = labels t := congrArg ofLex e
  exact Subtype.ext (by rw [← supp_labels s,← supp_labels t,f])

theorem blade_card : Fintype.card Blade = 210 := by
  rw [Fintype.card_subtype]
  have e : (univ.filter (fun s : Finset Orb => s.card=4)) = univ.powersetCard 4 := by
    ext s
    simp [mem_powersetCard]
  rw [e]
  exact coordinates

def numbering : Fin 210 ≃ Blade :=
  letI : LinearOrder Blade := LinearOrder.lift' (fun s => toLex (labels s)) lex_injective
  (Fintype.orderIsoFinOfCardEq Blade blade_card).toEquiv

def load (x : Fin 210 → ℂ) : Space :=
  WithLp.toLp 2 fun s => if hs : s.card = 4 then x (numbering.symm ⟨s,hs⟩) else 0
def read (X : Space) (i : Fin 210) := X (numbering i).val

theorem load_grade (x : Fin 210 → ℂ) : grade 4 (load x) := by
  intro s h
  exact dif_neg h

theorem load_at (x : Fin 210 → ℂ) (s : Blade) :
    load x s.val = x (numbering.symm s) := by
  simp [load,s.property]

theorem read_load (x : Fin 210 → ℂ) : read (load x) = x := by
  funext i
  rw [read,load_at,Equiv.symm_apply_apply]

theorem load_read (X : Space) (hx : grade 4 X) : load (read X) = X := by
  ext s : 1
  by_cases hs : s.card=4
  · rw [load_at (read X) ⟨s,hs⟩,read,Equiv.apply_symm_apply]
  · rw [load_grade _ _ hs,hx _ hs]

theorem load_surj (X : Space) (hx : grade 4 X) : ∃ x, load x = X := ⟨read X,load_read X hx⟩

theorem load_norm (x : Fin 210 → ℂ) : ‖load x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have e : ∑ s : Finset Orb with s.card = 4, ‖load x s‖^2 = ∑ s, ‖load x s‖^2 := by
    refine sum_subset (subset_univ _) ?_
    intro s _ h
    have ne : s.card ≠ 4 := by simpa using h
    simp [load_grade _ _ ne]
  rw [← e,sum_subtype _ (p:=fun s => s.card=4) (by simp)]
  exact Fintype.sum_equiv numbering.symm (fun s => ‖load x s.val‖^2)
    (fun i => ‖x i‖^2) (fun s => congrArg (fun z : ℂ => ‖z‖^2) (load_at x s))

theorem mass_total {X : Space} (hx : ‖X‖^2=1) :
    mass first X 0+mass first X 1+mass first X 2+mass first X 3+mass first X 4=1 :=
  (total_mass first X).trans hx

end Purity16
