import Factors
noncomputable section
namespace Columns
open SharedJ
set_option maxHeartbeats 9500000

theorem pairIdentity (l z : Fin 4 → ℂ) (realL : ∀ i, (l i).im=0) :
    out4 l z = ‖∑ i, l i*z i‖^2+∑ i, (mass l-2*‖l i‖^2)*‖z i‖^2 := by
  simp [out4,mass,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply,realL]
  ring

theorem off (l : Fin 4 → ℂ) (unit : mass l=1) (i j : Fin 4) (ne : i ≠ j) (z : ℂ) :
    (∑ k, if k=i ∨ k=j then (0:ℝ) else ‖l k*z‖^2) =
      (1-‖l i‖^2-‖l j‖^2)*‖z‖^2 := by
  have p (k : Fin 4) :
      (if k=i ∨ k=j then (0:ℝ) else ‖l k*z‖^2) =
      ‖l k‖^2*‖z‖^2-(if k=i then ‖l i‖^2*‖z‖^2 else 0)-
        (if k=j then ‖l j‖^2*‖z‖^2 else 0) := by
    by_cases h : k=i
    · subst k; simp [ne]
    by_cases g : k=j
    · subst k; simp [h]
    simp [h,g,mul_pow]
  unfold mass at unit
  simp only [p,Finset.sum_sub_distrib,← Finset.sum_mul,unit]
  simp
  ring

theorem expansion (l : Fin 4 → ℂ) (Y : Fin 4 → Fin 4 → ℂ)
    (realL : ∀ i, (l i).im=0) (unit : mass l=1) :
    let z := fun i => Y i i
    out4 l z + (∑ i, ∑ j, if i=j then (0:ℝ) else
       ∑ k, if k=i ∨ k=j then (0:ℝ) else ‖l k*Y i j‖^2) =
      ‖∑ i, l i*z i‖^2+(∑ i, (1-2*‖l i‖^2)*‖z i‖^2)+
        (∑ i, ∑ j, if i=j then (0:ℝ) else (1-‖l i‖^2-‖l j‖^2)*‖Y i j‖^2) := by
  dsimp only
  rw [pairIdentity _ _ realL,unit]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h]
  · simp only [if_neg h]; exact off l unit i j h _
#print axioms pairIdentity
#print axioms off
#print axioms expansion
end Columns
