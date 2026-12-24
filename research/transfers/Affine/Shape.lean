import Affine.Raise
import Affine.Endpoints
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

def polar (x : Space) : Form := fun i j => conj (coeff x i j)
theorem polar_alt (x : Space) : Alt (polar x) := by
  intro i j
  rw [polar,polar,coeff,coeff,pair_neg10,map_neg]

theorem polar_pair (x : Space) : pair (make (polar x) x) x = (wt (coeff x):ℂ) := by
  simp only [make,ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,wt,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [pair_put,polar,Complex.sq_norm,← Complex.mul_conj,coeff]
  ring

theorem form_gram {w : Form} (hw : Alt w) {y z : Space} (gz : grade 0 z)
    (ez : ‖z‖^2 = 648/125) (b : make w z = (9/5:ℂ) • y)
    (h : ∀ i, (5:ℂ) • dn w i y + put i z = 0) (i j : Orb) :
    ∑ k, w i k * conj (w j k) = if i=j then (9:ℂ)/25 else 0 := by
  have t (k : Orb) : up w k z = (9/5:ℂ) • take k y := by
    have e := comm hw k z
    rw [b,map_smul,take0 gz,show make w 0 = 0 by simp [make],zero_add] at e
    exact e.symm
  have ne : z ≠ 0 := by intro e;rw [e,norm_zero] at ez;norm_num at ez
  have a := congrArg (fun v => (9/5:ℂ) • take i v) (h j)
  dsimp only at a
  rw [map_add,map_smul,car',take0 gz,map_zero,sub_zero,dns,map_sum,smul_add,
    smul_comm (9/5:ℂ) (5:ℂ),smul_sum] at a
  have e (k : Orb) : (9/5:ℂ) • take i (conj (w j k) • take k y) =
      -(w i k * conj (w j k)) • z := by
    rw [map_smul,smul_comm (9/5:ℂ),← map_smul,← t,tl,take0 gz,map_zero,sub_zero,
      smul_smul,hw k i, mul_neg,mul_comm (conj (w j k))]
  simp only [e,← sum_smul,sum_neg_distrib,neg_smul,smul_neg,smul_smul] at a
  rw [map_zero,smul_zero] at a
  split_ifs at a ⊢
  · rw [← neg_smul,← add_smul] at a
    have d := (smul_eq_zero.mp a).resolve_right ne
    linear_combination -d/5
  · rw [smul_zero,add_zero,neg_eq_zero] at a
    exact (mul_eq_zero.mp ((smul_eq_zero.mp a).resolve_right ne)).resolve_left (by norm_num)

theorem square_shape (x : Space) (hx : grade 4 x) (nx : ‖x‖^2=1)
    (w : wt (coeff x) = 9/5) :
    ∃ B : Form, Alt B ∧ (∀ i j, ∑ k, B i k * conj (B j k) =
        if i=j then (9:ℂ)/25 else 0) ∧ ∃ c : ℂ, x = c • make B (make B vac) := by
  have n : wt (polar x) = 9/5 := by simpa [wt,polar] using w
  have l := pair_bound (make (polar x) x) x
  rw [polar_pair,w] at l
  have q := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [mul_pow,nx,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs] at q
  obtain ⟨y,z,_,gz,ez,a,b,_,h⟩ := align (polar_alt x) n hx nx q
  refine ⟨polar x,polar_alt x,form_gram (polar_alt x) gz ez b h,
    (125/648:ℂ) * z ∅,?_⟩
  rw [mul_smul,← pcs _ (z ∅),← pcs _ (z ∅),← vacuum z gz,b,pcs,a]
  module

#print axioms square_shape
end CPair
