import Proj91.Scale

/-! Nine local tests, one per pair of occupation counts.
They give an affine estimate on the unscaled field. -/
noncomputable section
namespace Proj91
open Fock16 Purity16 DeletionFock16 FourCut Finset
open CPair (occ dil)
set_option maxHeartbeats 5500000

def fit (A B C D E r l h : ℝ) : Prop :=
  A * r^4 * (r⁻¹)^4 ≤ E-4*l ∧
  B * r^4 * (r⁻¹)^2 ≤ E-3*l-h ∧ B * r^2 * (r⁻¹)^4 ≤ E-3*l+h ∧
  C * r^4 ≤ E-2*l-2*h ∧ C * r^2 * (r⁻¹)^2 ≤ E-2*l ∧ C * (r⁻¹)^4 ≤ E-2*l+2*h ∧
  D * r^2 ≤ E-l-h ∧ D * (r⁻¹)^2 ≤ E-l+h

theorem cost (x : Space) (unit : ‖x‖^2 = 1) (A B C D E r l h : ℝ)
    (rp : 0 < r) (test : fit A B C D E r l h) :
    budget (twist x r) A B C D E ≤
    E - l*occupation x - h*(2*(occ x 0 + occ x 1)-occupation x) := by
  obtain ⟨ta,tbp,tbm,tcp,tco,tcm,tdp,tdm⟩ := test
  have e0 : first 0 = 0 := rfl
  have e1 : first 1 = 1 := rfl
  have e2 : first 2 = 2 := rfl
  have e3 : first 3 = 3 := rfl
  have miss_sum (s : Finset Orb) : miss first s = ∑ i, if first i ∉ s then 1 else 0 := by
    rw [← sum_filter]
    simp [miss]
  conv_rhs => lhs; lhs; rw [← mul_one E,← unit]
  simp only [budget,mass,occupation,Fin.sum_univ_four,e0,e1,e2,e3,
    EuclideanSpace.norm_sq_eq,CPair.occ_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  have p := mul_le_mul_of_nonneg_right ta (sq_nonneg ‖x s‖)
  have q := mul_le_mul_of_nonneg_right tbp (sq_nonneg ‖x s‖)
  have r1 := mul_le_mul_of_nonneg_right tbm (sq_nonneg ‖x s‖)
  have u := mul_le_mul_of_nonneg_right tcp (sq_nonneg ‖x s‖)
  have v := mul_le_mul_of_nonneg_right tco (sq_nonneg ‖x s‖)
  have w := mul_le_mul_of_nonneg_right tcm (sq_nonneg ‖x s‖)
  have y := mul_le_mul_of_nonneg_right tdp (sq_nonneg ‖x s‖)
  have z := mul_le_mul_of_nonneg_right tdm (sq_nonneg ‖x s‖)
  by_cases a : (0 : Orb) ∈ s <;> by_cases b : (1 : Orb) ∈ s <;>
      by_cases c : (2 : Orb) ∈ s <;> by_cases d : (3 : Orb) ∈ s <;>
    norm_num [miss_sum,Fin.sum_univ_four,e0,e1,e2,e3,twist,dil,a,b,c,d,
      norm_mul,Real.norm_of_nonneg rp.le,abs_of_pos rp, abs_of_pos (inv_pos.mpr rp)] <;>
    linarith only [p,q,r1,u,v,w,y,z]

theorem weighted (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (A B C D E τ b e σ r l h : ℝ)
    (a0 : 0 < A) (b0 : 0 < b) (e0 : 0 < e) (d0 : 0 < E) (t0 : 0 ≤ τ)
    (bb : B = b+τ^2/E) (ee : D=e+1/b) (ss : σ=τ^2/e)
    (cond : 1/A+τ^2/b ≤ E) (rp : 0 < r) (rl : r ≤ 1) (test : fit A B C D E r l h)
    (cg : ∀ q g, BFProj.Common q g → q+σ*g^2 ≤ C) :
    M x + τ*r*Vout x ≤ E - l*occupation x - h*(2*(occ x 0 + occ x 1)-occupation x) := by
  have u := (support5 _ (twist_grade x hx r) _ _ _ _ _ _ _ _ _
    a0 b0 e0 d0 t0 bb ee ss cond cg).trans (cost x unit _ _ _ _ _ _ _ _ rp test)
  obtain ⟨m,v⟩ := twist_proj x r rp rl
  rw [m] at u
  linarith only [u,mul_le_mul_of_nonneg_left v t0]

end Proj91
#print axioms Proj91.cost
#print axioms Proj91.weighted
