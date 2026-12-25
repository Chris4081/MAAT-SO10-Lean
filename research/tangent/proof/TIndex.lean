import FermionGeometry.Load16

noncomputable section
namespace FT
open Purity16 Finset
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

def orderTable : List Four :=
  [![0,1,2,3],![0,1,2,4],![0,1,2,5],![0,1,2,6],![0,1,2,7],![0,1,2,8],![0,1,2,9],![0,1,3,4],![0,1,3,5],![0,1,3,6],![0,1,3,7],![0,1,3,8],![0,1,3,9],![0,1,4,5],![0,1,4,6],![0,1,4,7],![0,1,4,8],![0,1,4,9],![0,1,5,6],![0,1,5,7],![0,1,5,8],![0,1,5,9],![0,1,6,7],![0,1,6,8],![0,1,6,9],![0,1,7,8],![0,1,7,9],![0,1,8,9],![0,2,3,4],![0,2,3,5],![0,2,3,6],![0,2,3,7],![0,2,3,8],![0,2,3,9],![0,2,4,5],![0,2,4,6],![0,2,4,7],![0,2,4,8],![0,2,4,9],![0,2,5,6],![0,2,5,7],![0,2,5,8],![0,2,5,9],![0,2,6,7],![0,2,6,8],![0,2,6,9],![0,2,7,8],![0,2,7,9],![0,2,8,9],![0,3,4,5],![0,3,4,6],![0,3,4,7],![0,3,4,8],![0,3,4,9],![0,3,5,6],![0,3,5,7],![0,3,5,8],![0,3,5,9],![0,3,6,7],![0,3,6,8],![0,3,6,9],![0,3,7,8],![0,3,7,9],![0,3,8,9],![0,4,5,6],![0,4,5,7],![0,4,5,8],![0,4,5,9],![0,4,6,7],![0,4,6,8],![0,4,6,9],![0,4,7,8],![0,4,7,9],![0,4,8,9],![0,5,6,7],![0,5,6,8],![0,5,6,9],![0,5,7,8],![0,5,7,9],![0,5,8,9],![0,6,7,8],![0,6,7,9],![0,6,8,9],![0,7,8,9],![1,2,3,4],![1,2,3,5],![1,2,3,6],![1,2,3,7],![1,2,3,8],![1,2,3,9],![1,2,4,5],![1,2,4,6],![1,2,4,7],![1,2,4,8],![1,2,4,9],![1,2,5,6],![1,2,5,7],![1,2,5,8],![1,2,5,9],![1,2,6,7],![1,2,6,8],![1,2,6,9],![1,2,7,8],![1,2,7,9],![1,2,8,9],![1,3,4,5],![1,3,4,6],![1,3,4,7],![1,3,4,8],![1,3,4,9],![1,3,5,6],![1,3,5,7],![1,3,5,8],![1,3,5,9],![1,3,6,7],![1,3,6,8],![1,3,6,9],![1,3,7,8],![1,3,7,9],![1,3,8,9],![1,4,5,6],![1,4,5,7],![1,4,5,8],![1,4,5,9],![1,4,6,7],![1,4,6,8],![1,4,6,9],![1,4,7,8],![1,4,7,9],![1,4,8,9],![1,5,6,7],![1,5,6,8],![1,5,6,9],![1,5,7,8],![1,5,7,9],![1,5,8,9],![1,6,7,8],![1,6,7,9],![1,6,8,9],![1,7,8,9],![2,3,4,5],![2,3,4,6],![2,3,4,7],![2,3,4,8],![2,3,4,9],![2,3,5,6],![2,3,5,7],![2,3,5,8],![2,3,5,9],![2,3,6,7],![2,3,6,8],![2,3,6,9],![2,3,7,8],![2,3,7,9],![2,3,8,9],![2,4,5,6],![2,4,5,7],![2,4,5,8],![2,4,5,9],![2,4,6,7],![2,4,6,8],![2,4,6,9],![2,4,7,8],![2,4,7,9],![2,4,8,9],![2,5,6,7],![2,5,6,8],![2,5,6,9],![2,5,7,8],![2,5,7,9],![2,5,8,9],![2,6,7,8],![2,6,7,9],![2,6,8,9],![2,7,8,9],![3,4,5,6],![3,4,5,7],![3,4,5,8],![3,4,5,9],![3,4,6,7],![3,4,6,8],![3,4,6,9],![3,4,7,8],![3,4,7,9],![3,4,8,9],![3,5,6,7],![3,5,6,8],![3,5,6,9],![3,5,7,8],![3,5,7,9],![3,5,8,9],![3,6,7,8],![3,6,7,9],![3,6,8,9],![3,7,8,9],![4,5,6,7],![4,5,6,8],![4,5,6,9],![4,5,7,8],![4,5,7,9],![4,5,8,9],![4,6,7,8],![4,6,7,9],![4,6,8,9],![4,7,8,9],![5,6,7,8],![5,6,7,9],![5,6,8,9],![5,7,8,9],![6,7,8,9]]

def labelAt (i : Fin 210) : Four := orderTable.get ⟨i.val, by exact i.isLt⟩

theorem in_order : ∀ i : Fin 210, ∀ j : Fin 3, labelAt i j.castSucc < labelAt i j.succ := by
  decide +kernel

theorem lex_order : ∀ i : Fin 209, ∃ j : Fin 4,
    (∀ k : Fin 4, k < j → labelAt i.castSucc k = labelAt i.succ k) ∧
    labelAt i.castSucc j < labelAt i.succ j := by
  decide +kernel

theorem numbered (i : Fin 210) : labels (numbering i) = labelAt i := by
  have sm (j : Fin 210) : StrictMono (labelAt j) :=
    Fin.strictMono_iff_lt_succ.mpr (in_order j)
  have size (j : Fin 210) : (supp (labelAt j)).card = 4 := by
    rw [supp,card_image_of_injective _ (sm j).injective];simp
  let f : Fin 210 → Blade := fun j => ⟨_,size j⟩
  have eq (j : Fin 210) : labelAt j = labels (f j) :=
    Finset.orderEmbOfFin_unique (size j) (fun k => mem_image.mpr ⟨k,mem_univ _,rfl⟩) (sm j)
  letI inst : LinearOrder Blade := LinearOrder.lift' (fun s => toLex (labels s)) lex_injective
  letI : PartialOrder Blade := inst.toPartialOrder
  letI : Preorder Blade := inst.toPartialOrder.toPreorder
  letI : LT Blade := inst.toPartialOrder.toPreorder.toLT
  letI : LE Blade := inst.toPartialOrder.toPreorder.toLE
  have mon : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    change toLex (labels (f j.castSucc)) < toLex (labels (f j.succ))
    rw [← eq,← eq]
    exact lex_order j
  have same : f = numbering := by
    let h : (univ : Finset Blade).card = 210 := by rw [card_univ,blade_card]
    have hn : StrictMono numbering := (Fintype.orderIsoFinOfCardEq Blade blade_card).strictMono
    exact (orderEmbOfFin_unique h (fun _ => mem_univ _) mon).trans
      (orderEmbOfFin_unique h (fun _ => mem_univ _) hn).symm
  rw [← same,eq i]

end FT
#check FT.in_order
#print axioms FT.in_order
#check FT.lex_order
#print axioms FT.lex_order
#check FT.numbered
#print axioms FT.numbered
