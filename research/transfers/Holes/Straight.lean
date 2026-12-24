import Holes.Complement
/-! Unconditional Hodge-square estimates in dimensions eight and nine.
    These concern the exterior quantity directly, independently of any
    identification of the residual with that quantity. -/
noncomputable section
namespace ParticleHole
open Fock16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem eight (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1) (d : Fintype.card ι = 8) :
    2 * ‖⟪x,dual x⟫_ℂ‖^2 ≤ delta 4 x := by
  let z := ⟪x,dual x⟫_ℂ
  rw [← cross_delta x hx hu]
  by_cases hz : z = 0
  · change 2 * ‖z‖^2 ≤ _
    rw [hz,norm_zero]
    norm_num
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : phase (Finset.univ : Finset ι) = 1 := by
    have q := dual_inner (dual x) x
    rw [invol,inner_smul_left] at q
    have h : conj (phase (Finset.univ : Finset ι)) = 1 :=
      mul_right_cancel₀ hz (q.trans (one_mul _).symm)
    simpa using congrArg (starRingEnd ℂ) h
  have h (i j : ι) : ⟪take i x,take j (dual x)⟫_ℂ = if i=j then z/2 else 0 := by
    have p : ⟪take i x,take j (dual x)⟫_ℂ = ⟪take i x,take j (dual x)⟫_ℂ := rfl
    conv_lhs at p =>
      rw [dual_take,symmetry hp,dual_take',adj,car',inner_sub_right,←take_adj]
    by_cases ne : i=j
    · subst j
      rw [if_pos rfl] at p ⊢
      unfold z
      linear_combination -p/2
    · rw [if_neg (Ne.symm ne),inner_zero_right] at p
      rw [if_neg ne]
      linear_combination -p/2
  apply le_trans _ (cross_bound x (dual x))
  simp only [h]
  change 2 * ‖z‖^2 ≤ _
  have f (i j : ι) : (if i=j then z/2 else 0) * (if j=i then z/2 else 0) =
      if i=j then z/2*(z/2) else 0 := by by_cases h : i = j <;> simp [h,eq_comm]
  simp only [f,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,d,nsmul_eq_mul,norm_mul,norm_div]
  norm_num
  nlinarith

def direction (x : H ι) : V ι :=
  WithLp.toLp 2 fun k => ⟪x,take k (dual x)⟫_ℂ
def W (x : H ι) : ℝ := ‖direction x‖^2

theorem direction_apply (x : H ι) (k : ι) :
    direction x k = ⟪x,take k (dual x)⟫_ℂ := rfl

theorem phase_one (x : H ι) (hne : direction x ≠ 0) :
    phase (Finset.univ : Finset ι) = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, direction x i ≠ 0 := by
    by_contra! h
    exact hne (by ext i;exact h i)
  have q := dual_inner (dual x) (put i x)
  rw [invol,inner_smul_left,←dual_take,adj] at q
  have h : conj (phase (Finset.univ : Finset ι)) = 1 :=
    mul_right_cancel₀ hi (q.trans (one_mul _).symm)
  simpa using congrArg (starRingEnd ℂ) h

theorem mixed (x : H ι) (hne : direction x ≠ 0) (i j k : ι) :
    2 * ⟪take i x,take j (take k (dual x))⟫_ℂ =
    (if j=i then direction x k else 0) - (if k=i then direction x j else 0) := by
  have p : ⟪take i x,take j (take k (dual x))⟫_ℂ =
      ⟪take i x,take j (take k (dual x))⟫_ℂ := rfl
  conv_lhs at p =>
    rw [dual_take,dual_take,symmetry (phase_one x hne),dual_take',adj,adj,car',map_sub,
      inner_sub_right,car',inner_sub_right,←take_adj,take_take k j,inner_neg_right]
  have h (a : Prop) [Decidable a] (v : H ι) :
      ⟪x,if a then v else 0⟫_ℂ = if a then ⟪x,v⟫_ℂ else 0 := by split <;> simp
  rw [apply_ite (take k),map_zero,h,h] at p
  rw [direction_apply,direction_apply]
  linear_combination -p

theorem contraction (x : H ι) (hne : direction x ≠ 0) (i j : ι) :
    2 * ⟪take i x,take j (lower (direction x) (dual x))⟫_ℂ =
    (if j=i then (W x:ℂ) else 0) - conj (direction x i) * direction x j := by
  have norm : (W x:ℂ) = ∑ k, conj (direction x k) * direction x k := by
    rw [W,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    simp only [norm_cpl]
  simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,inner_sum,
    inner_smul_right,Finset.mul_sum]
  simp_rw [mul_left_comm (2:ℂ) (conj _),mixed x hne,mul_sub]
  rw [Finset.sum_sub_distrib,norm]
  split <;> simp_all only [mul_ite,mul_zero,if_pos,Finset.sum_ite_eq',
    Finset.mem_univ,Finset.sum_const_zero]

theorem nine (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1) (d : Fintype.card ι = 9) :
    2 * W x ≤ delta 4 x := by
  rw [← cross_delta x hx hu]
  by_cases hn : direction x = 0
  · rw [W,hn,norm_zero]
    norm_num
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 < W x := pow_pos (norm_pos_iff.mpr hn) _
  let Y := lower (direction x) (dual x)
  have crossY (s : Finset ι) :
      cross x Y s = -lower (direction x) (cross x (dual x) s) := by
    have a (i : ι) : take i Y = -lower (direction x) (take i (dual x)) := by
      simp only [Y,lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
        ←Finset.sum_neg_distrib,←smul_neg]
      exact Finset.sum_congr rfl fun j _ => by rw [take_take i j]
    simp only [cross,a,map_sum,map_smul,smul_neg,Finset.sum_neg_distrib]
  have upper : ∑ s, ‖cross x Y s‖^2 ≤ W x * ∑ s, ‖cross x (dual x) s‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [crossY,norm_neg,W]
    linarith only [pyth (direction x) (cross x (dual x) s),
      sq_nonneg ‖create (direction x) (cross x (dual x) s)‖]
  have norm : (W x:ℂ) = ∑ i, conj (direction x i) * direction x i := by
    rw [W,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    simp only [norm_cpl]
  let f (i j : ι) := ⟪take i x,take j Y⟫_ℂ
  let v (i : ι) := conj (direction x i) * direction x i
  have step (i j : ι) : 4*(f i j * f j i) =
      (if j=i then ((W x : ℂ)^2 - 2*W x*v i) else 0) + v i * v j := by
    rw [show 4*(f i j*f j i) = (2*f i j)*(2*f j i) by ring]
    unfold f Y v
    rw [contraction _ hn,contraction _ hn]
    by_cases e : j=i
    · subst j;simp only [if_true];ring
    · simp only [if_neg e, if_neg (Ne.symm e)];ring
  have ev : (∑ i, v i) = (W x:ℂ) := norm.symm
  have eq : ∑ i, ∑ j, f i j * f j i = 2 * (W x:ℂ)^2 := by
    apply mul_left_cancel₀ (show (4:ℂ)≠0 by norm_num)
    simp only [Finset.mul_sum,step,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,d,nsmul_eq_mul]
    rw [←Finset.mul_sum,ev]
    simp only [←Finset.mul_sum,←Finset.sum_mul,ev]
    norm_num
    ring
  have low := cross_bound x Y
  change ‖∑ i, ∑ j, f i j * f j i‖ ≤ _ at low
  rw [eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hw.le,
    show ‖(2:ℂ)‖ = 2 by norm_num] at low
  apply le_of_mul_le_mul_left _ hw
  linarith only [low,upper]
#print axioms eight
#print axioms nine
end ParticleHole
