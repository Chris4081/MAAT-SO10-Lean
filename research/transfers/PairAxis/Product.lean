import FermionGeometry.Bridge16
/-! Product of a two-form and a Fock vector. All adjoints use the
complex Hermitian convention, with conjugation in the first slot. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000
abbrev I := Fin 6

def oneForm : Ext →ₗ[ℂ] Out where
  toFun x := WithLp.toLp 2 fun i => x {i}
  map_add' x y := by ext i : 1; rfl
  map_smul' c x := by ext i : 1; rfl

theorem down {n : ℕ} {x : Ext} (hx : grade (n+1) x) (i : I) : grade n (take i x) := by
  intro s ne
  rw [take_at]
  split
  · rfl
  · rename_i h
    rw [hx _ (by rw [Finset.card_insert_of_notMem h];omega),mul_zero]

theorem up {n : ℕ} {x : Ext} (hx : grade n x) (i : I) : grade (n+1) (put i x) := by
  intro s ne
  rw [put_at]
  split
  · rename_i h
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
    rw [hx _ (by rw [Finset.card_erase_of_mem h];omega),mul_zero]
  · rfl

theorem upV {n : ℕ} {x : Ext} (hx : grade n x) (u : Out) :
    grade (n+1) (create u x) := by
  intro s ne
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
    show ∀ i, put i x s = 0 from fun i => up hx i s ne,smul_zero,Finset.sum_const_zero]

theorem downV {n : ℕ} {x : Ext} (hx : grade (n+1) x) (u : Out) :
    grade n (lower u x) := by
  intro s ne
  simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
    show ∀ i, take i x s = 0 from fun i => down hx i s ne,smul_zero,Finset.sum_const_zero]

theorem one_norm {x : Ext} (hx : grade 1 x) : ‖oneForm x‖=‖x‖ := by
  have e : ‖oneForm x‖^2=‖x‖^2 := by
    rw [Blocks16.vector_row x hx, EuclideanSpace.norm_sq_eq]
    rfl
  nlinarith only [e,norm_nonneg (oneForm x),norm_nonneg x]

theorem build {x : Ext} (hx : grade 1 x) : create (oneForm x) vac = x := by
  ext s : 1
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
    smul_eq_mul,put_vac,EuclideanSpace.single_apply]
  by_cases h : s.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [if_true,mul_one];rfl
    · intro l _ hl
      simp [Ne.symm hl]
  · rw [hx s h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun eq => h (by rw [eq];simp)),mul_zero]

def mul2 (x y : Ext) := (2:ℂ)⁻¹ • ∑ i, put i (create (oneForm (take i x)) y)

theorem grade_mul2 {n : ℕ} (x : Ext) {y : Ext} (hy : grade n y) :
    grade (n+2) (mul2 x y) := by
  intro s ne
  rw [mul2,PiLp.smul_apply,eval_sum,Finset.sum_eq_zero,smul_zero]
  intro i _
  exact up (upV hy _) _ s ne

theorem from_vac {x : Ext} (hx : grade 2 x) : mul2 x vac=x := by
  have eq : ∑ i, put i (take i x) = (2:ℂ) • x := by
    ext s : 1
    rw [eval_sum,PiLp.smul_apply,smul_eq_mul]
    simp only [put_take_at,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    by_cases h : s.card = 2
    · rw [h];simp
    · rw [hx s h,mul_zero,mul_zero]
  rw [mul2]
  simp_rw [build (down hx _)]
  rw [eq,inv_smul_smul₀ (by norm_num)]

theorem moved (x y : Ext) (u : Out) :
    mul2 x (create u y)=create u (mul2 x y) := by
  rw [mul2,mul2,map_smul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BE16.swap,skew, map_neg]

theorem paired (x y z : Ext) : pair (mul2 x y) z = -pair y (mul2 x z) := by
  simp only [mul2,map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply,pair_put,pair_create]
  simp_rw [BE16.swap, map_neg]
  simp [Finset.sum_neg_distrib]

theorem coord {x : Ext} (hx : grade 2 x) (y : Ext) (i j : I) :
    pair (put i x) (put j y) = -Phi16.vol (put i (put j (mul2 x y))) := by
  rw [pair_put,← pvac,← create_axis i,← create_axis j,← moved,← moved,← paired,from_vac hx]

#print axioms coord
end PairAxis
