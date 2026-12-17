import MAATSO10.Degree
import MAATSO10.Stability
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace MAAT
open Polynomial Filter

theorem leading_nonneg (p : Polynomial ℝ) (hp : p.natDegree ≤ 5)
    (b : ℝ) (hb : ∀ t, b ≤ p.eval t) : 0 ≤ p.coeff 5 := by
  by_contra! h
  have he := le_antisymm hp (le_natDegree_of_ne_zero h.ne)
  have hc : p.leadingCoeff ≤ 0 := by rw [leadingCoeff,he]; exact h.le
  have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨t,ht⟩ := ((p.tendsto_atBot_of_leadingCoeff_nonpos hd hc).eventually
    (eventually_lt_atBot b)).exists
  exact (not_lt.mpr (hb t)) ht

lemma opposite_ray (p : Poly) (x : Four) :
    (ray p ((-1:ℝ) • x)).coeff 5 = -(ray p x).coeff 5 := by
  simp only [ray,finset_sum_coeff,coeff_C_mul_X_pow,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · unfold Finsupp.sum at h
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,h.symm]
    ring
  · simp

theorem drop_fifth {f : Four → ℝ} {x₀ : Four} (hf : DegreeLE 5 f) (hm : GlobalAt f x₀) :
    DegreeLE 4 f := by
  obtain ⟨p,hp,ep⟩ := hf
  have hnn : ∀ x, 0 ≤ (ray p x).coeff 5 := by
    intro x
    apply leading_nonneg _ ((ray_degree p x).trans hp) (f x₀)
    intro t; rw [ray_eval,ep]; exact hm _
  have hz : ∀ x, (ray p x).coeff 5 = 0 := by
    intro x
    have hu := hnn ((-1 : ℝ) • x)
    rw [opposite_ray] at hu
    exact le_antisymm (neg_nonneg.mp hu) (hnn x)
  let q : Poly := ∑ d ∈ p.support, if (d.sum fun _ e => e) ≤ 4 then
    MvPolynomial.monomial d (MvPolynomial.coeff d p) else 0
  refine ⟨q,MvPolynomial.totalDegree_finsetSum_le ?_,?_⟩
  · intro d _
    split_ifs with h
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans h
    · simp
  intro x
  rw [← ep,← add_zero (MvPolynomial.eval x q),← hz x]
  rw [MvPolynomial.eval_eq x p]
  unfold q ray
  rw [map_sum,finset_sum_coeff,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := (MvPolynomial.le_totalDegree hd).trans hp
  rw [coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₃
  · omega
  · simp [MvPolynomial.eval_monomial,Finsupp.prod]
  · simp
  · omega
end MAAT
