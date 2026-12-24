import FermionGeometry.DeleteSector16
noncomputable section
namespace DeletionFock16
open Fock16
set_option maxHeartbeats 6000000

theorem pair_neg {ι : Type} [LinearOrder ι] [Fintype ι]
    (h : phase (Finset.univ : Finset ι) = -1) (X Y : H ι) : pair X Y = -pair Y X := by
  let e : Finset ι ≃ Finset ι := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  rw [pair_formula,pair_formula,← Finset.sum_neg_distrib]
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have eq : phase sᶜ * phase s = -1 :=
    (Finset.prod_compl_mul_prod s _).trans h
  have n : phase sᶜ = -phase s := by
    calc phase sᶜ = phase sᶜ * (phase s * phase s) := by rw [phase_sq,mul_one]
         _ = -phase s := by rw [←mul_assoc,eq,neg_one_mul]
  change phase sᶜ * X sᶜ * Y (sᶜ)ᶜ = _
  rw [compl_compl,n]
  ring

theorem sg_all {n : ℕ} (i : Fin n) : sg i Finset.univ = (-1:ℂ)^i.val := by
  have e : (Finset.univ.filter fun k => k < i) = Finset.Iio i := by ext; simp
  rw [sg,←Finset.prod_filter,Finset.prod_const,e,Fin.card_Iio]

theorem univ6 : phase (Finset.univ : Finset (Fin 6)) = -1 := by
  norm_num [phase,sg_all,Fin.prod_univ_succ]

theorem univ10 : phase (Finset.univ : Finset (Fin 10)) = -1 := by
  norm_num [phase,sg_all,Fin.prod_univ_succ]

theorem pair_neg6 (X Y : H (Fin 6)) : pair X Y = -pair Y X :=
  pair_neg univ6 X Y

theorem pair_neg10 (X Y : H (Fin 10)) : pair X Y = -pair Y X :=
  pair_neg univ10 X Y

theorem term_symm (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) :
    term X k l i j = term X l k i j := by
  have t := skew (axis j) (axis i) (block X l)
  rw [create_axis, create_axis] at t
  unfold term
  rw [pair_neg10,←pair_put,←pair_put j (put i (block X l)),t,map_neg,
    LinearMap.neg_apply]

theorem both_eq (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) :
    both X k l i j = 2*term X k l i j := by
  rw [both,term_symm X l k,two_mul]

theorem both_rev (X : Slices16.Field) (k l : ℕ) (i j : Fin 10) :
    both X k l i j = 2*term X l k i j := by
  rw [both,term_symm X k l,two_mul]

end DeletionFock16
