import PairAxis.Product
/-! Annihilation of a two-form product and its norm. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem interact (v : Out) (y : Ext) (j : I) :
    take j (create v y) = v j • y - create v (take j y) := by
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,car',smul_sub,
    Finset.sum_sub_distrib,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem cross (x : Ext) (i j : I) : oneForm (take i x) j = -oneForm (take j x) i := by
  have t := congrArg (fun z : Ext => z ∅) (take_take j i x)
  change take i x {j} = -take j x {i}
  simpa only [PiLp.neg_apply,take_at j (take i x),take_at i (take j x),
    Finset.notMem_empty,if_false,sg,Finset.prod_empty,one_mul] using t

theorem take_mul (x y : Ext) (j : I) :
    take j (mul2 x y) = create (oneForm (take j x)) y + mul2 x (take j y) := by
  have swap : (∑ i, oneForm (take i x) j • put i y) = -create (oneForm (take j x)) y := by
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cross,neg_smul]
  simp only [mul2,map_smul,map_sum,car',interact,map_sub,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,swap]
  module

theorem lower_mul {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) (u : Out) :
    lower u (mul2 x y) =
      create (oneForm (lower u x)) y + create (oneForm (lower u y)) x := by
  have d : mul2 x (lower u y) = create (oneForm (lower u y)) x := by
    rw [← build (downV hy u)]
    rw [moved,from_vac hx]
    rw [build (downV hy u)]
  rw [← d]
  have add : mul2 x (lower u y) = ∑ i, conj (u i) • mul2 x (take i y) := by
    simp only [mul2,lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [add]
  change lower u _ = C (oneForm (lower u x)) y + _
  simp only [lower,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    take_mul,smul_add,Finset.sum_add_distrib]
  rfl

theorem lower_norm {x y : Ext} (hx : grade 2 x) (hy : grade 2 y)
    (u : Out) (hu : ‖u‖=1) :
    ‖lower u (mul2 x y)‖ ≤ ‖lower u x‖ * ‖create u y‖ + ‖lower u y‖ * ‖create u x‖ := by
  have l (w : Ext) : ‖lower u w‖ ≤ ‖create u (lower u w)‖ := by
    have d : lower u (lower u w) = 0 := by
      have e : (2:ℂ) • lower u (lower u w) = 0 := by
        rw [two_smul,add_eq_zero_iff_eq_neg];exact skew_lower u u w
      exact (smul_eq_zero.mp e).resolve_left (by norm_num)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := pyth u (lower u w)
    rw [d,norm_zero,hu] at h
    linarith only [h]
  apply (l _).trans
  rw [lower_mul hx hy,map_add,skew,skew u (oneForm (lower u y))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg,← one_norm (downV hx u)]
    exact bound _ _
  · rw [norm_neg,← one_norm (downV hy u)]
    exact bound _ _

#print axioms lower_norm
end PairAxis
