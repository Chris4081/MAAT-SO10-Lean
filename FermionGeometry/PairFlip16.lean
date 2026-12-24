import FermionGeometry.DeletionFock16
noncomputable section
namespace YRows16
open Fock16 DeletionFock16
set_option maxHeartbeats 4200000

theorem flip6 (x y : H (Fin 6)) : pair x y = -pair y x := by
  have full : phase (Finset.univ : Finset (Fin 6)) = -1 := by
    have all : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
    simp only [phase,sg,all]
    simp (config := {decide := true})
  have sgc (s : Finset (Fin 6)) : phase sᶜ = -phase s := by
    have h : phase s * phase sᶜ = phase (Finset.univ : Finset (Fin 6)) :=
      Finset.prod_mul_prod_compl s _
    rw [full] at h
    calc
      _ = (phase s * phase s)*phase sᶜ := by rw [phase_sq,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_neg_one]
  let e : Finset (Fin 6) ≃ Finset (Fin 6) := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  rw [pair_formula,pair_formula]
  conv_lhs => rw [← Equiv.sum_comp e]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  change phase sᶜ*x sᶜ*y sᶜᶜ = _
  rw [compl_compl,sgc]
  ring

end YRows16
