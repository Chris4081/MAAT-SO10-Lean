import Orbit89.Base

/- Shrinking sector zero converts the extreme profile to the sharp
   Yang bound. We keep the actual polar matrix, not just its existence. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 CPair
open scoped ComplexConjugate
set_option maxHeartbeats 4200000

theorem shrink_norm (x : Space) :
    ‖shrink x‖^2 = ‖x‖^2 - 8/9 * mass first x 0 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mass,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [shrink_apply]
  split <;> norm_num [norm_div,div_pow]; ring

def renorm (x : Space) : Space := (Real.sqrt (9/5) : ℂ) • shrink x

theorem renorm_grade {x : Space} (hx : grade 4 x) : grade 4 (renorm x) := by
  intro s ne
  simp [renorm,shrink_grade hx s ne]

theorem renorm_norm {x : Space} (n : ‖x‖^2 = 1) (p : Dual89.profile x) :
    ‖renorm x‖^2 = 1 := by
  rw [renorm,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),shrink_norm,n,p.1]
  norm_num

theorem coeff_scale (x : Space) (a : ℂ) (i j : Orb) :
    CPair.coeff (a • x) i j = a*a*CPair.coeff x i j := by
  simp [CPair.coeff,mul_assoc]

theorem wt_scale (x : Space) (a : ℂ) :
    CPair.wt (CPair.coeff (a • x)) = (‖a‖^2)^2 * CPair.wt (CPair.coeff x) := by
  unfold CPair.wt
  rw [← mul_div_assoc]
  simp only [coeff_scale,norm_mul,mul_pow,Finset.mul_sum,← _root_.sq,norm_pow]

theorem yang_bound (y : Space) (h : grade 4 y) (n : ‖y‖^2 = 1) :
    CPair.wt (CPair.coeff y) ≤ 9/5 := by
  obtain ⟨x,rfl⟩ := load_surj _ h
  have hn := (load_norm x).symm.trans n
  rw [weight,fock_purity _ h n]
  change 2-32*Paper16.P₁ x+36*Paper16.P₂ x ≤ _
  linarith only [CPair.affine x hn,YangOrbit.one_min x hn]

theorem extremal (x : Space) (hx : grade 4 x) (n : ‖x‖^2 = 1) (p : Dual89.profile x)
    (low : 5/9 ≤ CPair.wt (CPair.coeff (shrink x))) :
    CPair.wt (CPair.coeff (renorm x)) = 9/5 := by
  refine le_antisymm (yang_bound _ (renorm_grade hx) (renorm_norm n p)) ?_
  rw [renorm,wt_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  linarith only [low]

theorem polar_shape (x : Space) (hx : grade 4 x) (nx : ‖x‖^2=1)
    (w : CPair.wt (CPair.coeff x) = 9/5) :
    (∀ i j, ∑ k, polar x i k * conj (polar x j k) =
        if i=j then (9:ℂ)/25 else 0) ∧
    ∃ c : ℂ, x = c • make (polar x) (make (polar x) vac) := by
  have n : CPair.wt (polar x) = 9/5 := by simpa [CPair.wt,polar] using w
  have l := pair_bound (make (polar x) x) x
  rw [polar_pair,w] at l
  have q := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [mul_pow,nx,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs] at q
  obtain ⟨y,z,_,gz,ez,a,b,_,h⟩ := align (polar_alt x) n hx nx q
  refine ⟨form_gram (polar_alt x) gz ez b h,(125/648:ℂ) * z ∅,?_⟩
  rw [mul_smul,← pcs _ (z ∅),← pcs _ (z ∅),← vacuum z gz,b,pcs,a]
  module

theorem polar_zero {x : Space} (v : FourCut.Vout x = 0)
    (stay : ∀ i : Fin 4, ∀ j : Fin 10, DeletionFock16.coeff (shrink x) (first i) j =
      DeletionFock16.coeff x (first i) j) :
    ∀ i j : Orb, i.val < 4 → 4 ≤ j.val → polar (renorm x) i j = 0 := by
  have z : vn x = 0 := by rw [← FourCut.v_sq,v];norm_num
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ =>
      sq_nonneg ‖DeletionFock16.coeff x (first i) (last j)‖)).mp z
  intro i j hi hj
  let a : Fin 4 := ⟨i.val,hi⟩
  let b : Fin 6 := ⟨j.val-4,by omega⟩
  have eq : last b = j := by
    apply Fin.ext
    change 4 + (j.val-4) = j.val
    omega
  have u := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg ‖DeletionFock16.coeff x (first a) (last k)‖)).mp
    (e a (Finset.mem_univ _)) b (Finset.mem_univ _)
  have f : CPair.coeff (shrink x) i j = 0 := by
    change DeletionFock16.coeff (shrink x) j (first a) = 0
    rw [coeff_skew,stay,← eq,norm_eq_zero.mp (sq_eq_zero_iff.mp u),neg_zero]
  rw [polar,renorm,coeff_scale,f,mul_zero,map_zero]

end Orbit89
#check Orbit89.shrink_norm
#print axioms Orbit89.shrink_norm
#check Orbit89.renorm_grade
#print axioms Orbit89.renorm_grade
#check Orbit89.renorm_norm
#print axioms Orbit89.renorm_norm
#check Orbit89.coeff_scale
#print axioms Orbit89.coeff_scale
#check Orbit89.wt_scale
#print axioms Orbit89.wt_scale
#check Orbit89.yang_bound
#print axioms Orbit89.yang_bound
#check Orbit89.extremal
#print axioms Orbit89.extremal
#check Orbit89.polar_shape
#print axioms Orbit89.polar_shape
#check Orbit89.polar_zero
#print axioms Orbit89.polar_zero
