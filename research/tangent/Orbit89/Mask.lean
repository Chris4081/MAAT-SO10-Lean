import Orbit89.Defect

/- Retain the two diagonal blocks of the actual polar matrix. This
   ensures that the ensuing normal form respects the four/six split. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 CPair FourCut
open scoped ComplexConjugate
set_option maxHeartbeats 4200000

def mask (x : Space) : Form := fun i j =>
  if i.val < 4 ↔ j.val < 4 then polar x i j else 0

theorem mask_alt (x : Space) : Alt (mask x) := by
  intro i j
  by_cases h : i.val < 4 ↔ j.val < 4
  · rw [mask,mask,if_pos h,if_pos h.symm,polar_alt]
  · rw [mask,mask,if_neg h,if_neg (mt Iff.symm h),neg_zero]

theorem mask_cross (x : Space) (i j : Orb) (hi : i.val < 4) (hj : 4 ≤ j.val) :
    mask x i j = 0 := if_neg fun h => (not_lt.mpr hj) (h.mp hi)

theorem mask_pair (x : Space) :
    pair (make (mask x) x) x = (CPair.wt (mask x):ℂ) := by
  simp only [make,ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,CPair.wt,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pair_put,mask]
  split
  · rw [polar,Complex.norm_conj,Complex.sq_norm,← Complex.mul_conj,CPair.coeff]; ring
  · simp

theorem mask_weight (x : Space) :
    CPair.wt (mask x) = CPair.wt (CPair.coeff x) - vn x := by
  have same (i j : Orb) (h : i.val < 4 ↔ j.val < 4) :
      ‖mask x i j‖^2 = ‖CPair.coeff x i j‖^2 := by rw [mask,if_pos h,polar,Complex.norm_conj]
  have aa (i j : Fin 4) := same (first i) (first j) (by revert i j;decide)
  have bb (i j : Fin 6) := same (last i) (last j) (by revert i j;decide)
  have z (i : Fin 4) (j : Fin 6) : mask x (first i) (last j) = 0 :=
    mask_cross x _ _ (by revert i; decide) (by revert j;decide)
  have r (j : Fin 6) (i : Fin 4) : mask x (last j) (first i) = 0 := by
    rw [mask_alt,z,neg_zero]
  have op (i : Fin 4) (j : Fin 6) :
      ‖CPair.coeff x (first i) (last j)‖^2 = ‖CPair.coeff x (last j) (first i)‖^2 := by
    rw [CPair.coeff,pair_neg10,norm_neg];rfl
  unfold CPair.wt
  simp only [split_ten,Finset.sum_add_distrib,aa,bb,z,r,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,op]
  have e : (∑ j : Fin 6, ∑ i : Fin 4, ‖CPair.coeff x (last j) (first i)‖^2) = vn x :=
    Finset.sum_comm
  have f : (∑ i : Fin 4, ∑ j : Fin 6, ‖CPair.coeff x (last j) (first i)‖^2) = vn x := rfl
  rw [e,f];ring

theorem mask_defect (x : Space) :
    (9/5)*(‖shrink x‖^2)^2 - CPair.wt (mask (shrink x)) =
      yangDeficit (shrink x) + Vout x ^ 2 := by
  rw [mask_weight,yangDeficit,v_sq]
  have e : vn (shrink x) = vn x := by simp only [vn,shrink_coeff]
  rw [e]; ring
end Orbit89
#check Orbit89.mask_alt
#print axioms Orbit89.mask_alt
#check Orbit89.mask_cross
#print axioms Orbit89.mask_cross
#check Orbit89.mask_pair
#print axioms Orbit89.mask_pair
#check Orbit89.mask_weight
#print axioms Orbit89.mask_weight
#check Orbit89.mask_defect
#print axioms Orbit89.mask_defect
