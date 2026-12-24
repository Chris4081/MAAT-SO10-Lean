import PairAxis.Product
/-! In dimension six every five-form is controlled by one vector.
Testing with that vector gives norm constant one after deleting an axis. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem top_eq {x : Ext} (hx : grade 6 x) : ‖x‖^2 = ‖Phi16.vol x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rfl
  · intro s _ ne
    have q : s.card ≠ 6 := fun h => ne (Finset.eq_univ_of_card s (by simpa using h))
    simp [hx s q]

theorem five_norm {w : Ext} (hw : grade 5 w) (a : ℝ) (ha : 0 ≤ a)
    (test : ∀ v : Out, ‖Phi16.vol (create v w)‖ ≤ ‖v‖*a) : ‖w‖ ≤ a := by
  let v : Out := WithLp.toLp 2 fun i => conj (Phi16.vol (put i w))
  have p := trace_basis w hw (EuclideanSpace.basisFun (Fin 6) ℂ)
  have ds (i : I) : create (EuclideanSpace.basisFun I ℂ i) w = put i w := by
    simp [create,EuclideanSpace.single_apply,ite_smul]
  simp_rw [ds,top_eq (up hw _)] at p
  norm_num at p
  have vn : ‖v‖=‖w‖ := by
    have e : ‖v‖^2=‖w‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [v,PiLp.toLp_apply,RCLike.norm_conj] using p
    nlinarith only [e,norm_nonneg v,norm_nonneg w]
  have e : Phi16.vol (create v w) = ⟪v,v⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp [create,LinearMap.sum_apply,LinearMap.smul_apply,v,RCLike.inner_apply]
  have q := test v
  rw [e,inner_self_eq_norm_sq_to_K,norm_pow] at q
  change ‖(‖v‖:ℂ)‖^2 ≤ _ at q
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),vn,sq] at q
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · rw [← hz]; exact ha
  · exact le_of_mul_le_mul_left q hp

theorem tested {x : Ext} (hx : grade 2 x) (y : Ext) (u v : Out) (hu : ‖u‖=1) :
    ‖Phi16.vol (create v (create u (mul2 x y)))‖ ≤ ‖v‖*(‖create u x‖ * ‖create u y‖) := by
  rw [skew,map_neg,norm_neg,← pvac,← moved,← moved,← neg_neg (pair vac _),← paired,from_vac hx,norm_neg,
      ← pair_create]
  let Z := lower u (create u y)
  have ex : pair (create u x) (create v y) = pair (create u x) (create v Z) := by
    have eq : y = Z+create u (lower u y) := by
      simpa only [hu,Complex.ofReal_one,one_pow,one_smul] using (ac u y).symm
    have n : create u (create u x)=0 := by
      have h : (2:ℂ) • create u (create u x) = 0 := by
        rw [two_smul,add_eq_zero_iff_eq_neg];exact skew u u x
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    conv_lhs => rhs;rw [eq]
    rw [map_add,map_add,skew v u,map_neg,← pair_create u,n,map_zero,
      LinearMap.zero_apply,neg_zero,add_zero]
  have low : ‖Z‖ ≤ ‖create u y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have t := pyth u (create u y)
    rw [hu,one_pow,one_mul] at t
    linarith only [t,sq_nonneg ‖create u (create u y)‖]
  rw [ex,mul_left_comm]
  exact (pair_bound _ _).trans (mul_le_mul_of_nonneg_left ((bound v Z).trans
    (mul_le_mul_of_nonneg_left low (norm_nonneg _))) (norm_nonneg _))

theorem create_norm {x y : Ext} (hx : grade 2 x) (hy : grade 2 y)
    (u : Out) (hu : ‖u‖=1) :
    ‖create u (mul2 x y)‖ ≤ ‖create u x‖ * ‖create u y‖ :=
  five_norm (upV (grade_mul2 x hy) u) _ (by positivity) (fun v => tested hx y u v hu)

#print axioms create_norm
end PairAxis
