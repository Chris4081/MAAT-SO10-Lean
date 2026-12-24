import FermionGeometry.DeletionFock16
import FermionGeometry.Master15
noncomputable section
namespace DeletionFock16
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3000000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def axis (i : ι) : V ι := EuclideanSpace.single i 1

theorem axis_orth (e : Fin 4 ↪ ι) : Orthonormal ℂ (fun i => axis (e i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [axis,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply]

theorem create_axis (i : ι) : create (axis i) = put i := by
  unfold create
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,EuclideanSpace.single_apply,h]
  · simp

theorem create_axis_norm (i : ι) (X : H ι) :
    ‖create (axis i) X‖^2 = ∑ s, if i ∈ s then 0 else ‖X s‖^2 := by
  rw [create_axis]
  have z : ⟪put i X,put i X⟫_ℂ = ∑ s, if i ∈ s then 0 else (‖X s‖:ℂ)^2 := by
    rw [adj,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro s _
    rw [take_put_at]
    split
    · exact inner_zero_right _
    · exact inner_self_eq_norm_sq_to_K _
  rw [inner_self_eq_norm_sq_to_K] at z
  apply Complex.ofReal_injective
  push_cast
  refine z.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  split <;> simp

def miss (e : Fin 4 ↪ ι) (s : Finset ι) : ℕ := (Finset.univ.filter fun i => e i ∉ s).card
def mass (e : Fin 4 ↪ ι) (X : H ι) (k : ℕ) : ℝ :=
  ∑ s, if miss e s = k then ‖X s‖^2 else 0
def wt (k : ℕ) : ℝ :=
  if k=1 then 0.48 else if k=2 then 0.897 else if k=4 then 0.65 else 1
def scaled (e : Fin 4 ↪ ι) (X : H ι) : H ι :=
  WithLp.toLp 2 fun s => (wt (miss e s) : ℂ) * X s

omit [Fintype ι] in
theorem miss_le (e : Fin 4 ↪ ι) (s : Finset ι) : miss e s ≤ 4 := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem weight_trace (e : Fin 4 ↪ ι) (X : H ι) :
    ∑ i, ‖create (axis (e i)) X‖^2 = ∑ s, (miss e s : ℝ)*‖X s‖^2 := by
  simp only [create_axis_norm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [miss,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem total_mass (e : Fin 4 ↪ ι) (X : H ι) :
    mass e X 0+mass e X 1+mass e X 2+mass e X 3+mass e X 4 = ‖X‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [mass,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have mx := miss_le e s
  generalize miss e s = k at *
  interval_cases k <;> norm_num

theorem weighted (e : Fin 4 ↪ ι) (X : H ι) :
    ∑ i, ‖create (axis (e i)) X‖^2 =
      mass e X 1 + 2*mass e X 2 + 3*mass e X 3 + 4*mass e X 4 := by
  rw [weight_trace]
  simp only [mass,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have mx := miss_le e s
  generalize miss e s = k at *
  interval_cases k <;> norm_num

theorem scaled_mass (e : Fin 4 ↪ ι) (X : H ι) (k : ℕ) :
    mass e (scaled e X) k = wt k ^2 * mass e X k := by
  rw [mass,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : miss e s=k
  · simp [scaled,h,mul_pow,Real.norm_eq_abs]
  · simp [h]

theorem scaled_weighted (e : Fin 4 ↪ ι) (X : H ι) :
    ∑ i, ‖create (axis (e i)) (scaled e X)‖^2 =
      High15.I (mass e X 1) (mass e X 2) (mass e X 3) (mass e X 4) := by
  rw [weighted,scaled_mass,scaled_mass,scaled_mass,scaled_mass]
  norm_num [wt,High15.I]
  ring

theorem scaled_bound (e : Fin 4 ↪ ι) (X : H ι) :
    (∑ i, ‖sq (scaled e X) (axis (e i))‖^2) ≤
      (High15.I (mass e X 1) (mass e X 2) (mass e X 3) (mass e X 4))^2/4 := by
  rw [← scaled_weighted e X]
  exact deletion (scaled e X) (axis_orth e)

end DeletionFock16
