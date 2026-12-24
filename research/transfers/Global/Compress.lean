import Global.Reflect
import Global.OffDiag

/-! Upper Rayleigh bounds on a coordinate subspace and their transport
by orbital reflections inside that subspace. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open DeletionFock16 (axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

def Compressed (x : Space) (S : Finset Orb) (U : ℝ) : Prop :=
  ∀ v : V Orb, ‖v‖ = 1 → (∀ i, i ∉ S → v i = 0) → ‖lower v x‖^2 ≤ U

theorem lower_diag (x : Space) (hx : grade 4 x)
    (diag : ∀ i j : Orb, i ≠ j → gamma (tensor x) 1 (fun _ => i) (fun _ => j) = 0)
    (v : V Orb) :
    ‖lower v x‖^2 = ∑ i, ‖v i‖^2 * occ x i := by
  have h : ⟪lower v x,lower v x⟫_ℂ =
      ∑ i, (‖v i‖:ℂ)^2 * (‖take i x‖:ℂ)^2 := by
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K,norm_smul,Complex.norm_conj]
      change ((‖v i‖ * ‖take i x‖ : ℝ):ℂ)^2 = _
      rw [Complex.ofReal_mul,mul_pow]
    · intro j _ hj
      rw [inner_smul_left,inner_smul_right,natural_inner x hx j i (diag j i hj),
        mul_zero,mul_zero]
    · simp
  rw [inner_self_eq_norm_sq_to_K] at h
  change (‖lower v x‖:ℂ)^2 = _ at h
  unfold occ
  exact_mod_cast h

theorem compressed_init (x : Space) (hx : grade 4 x)
    (diag : ∀ i j : Orb, i ≠ j → gamma (tensor x) 1 (fun _ => i) (fun _ => j) = 0)
    {S : Finset Orb} {U : ℝ} (h : ∀ i ∈ S, occ x i ≤ U) : Compressed x S U := by
  intro v hv sv
  rw [lower_diag x hx diag]
  have s : ∑ i, ‖v i‖^2 * U = U := by rw [← sum_mul,← EuclideanSpace.norm_sq_eq,hv];ring
  conv_rhs => rw [← s]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)
  simp [sv i hi]

theorem compressed_axis {x : Space} {S : Finset Orb} {U : ℝ}
    (h : Compressed x S U) {i : Orb} (hi : i ∈ S) : occ x i ≤ U := by
  have e : lower (axis i) x = take i x := by
    simp [lower,axis,EuclideanSpace.single_apply,ite_smul]
  rw [occ,←e]
  apply h _ (by simp [axis])
  intro j hj
  have ne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
  simp [axis,EuclideanSpace.single_apply,ne]

theorem mixed_car (v u : V Orb) (x : Space) :
    lower v (create u x) = ⟪v,u⟫_ℂ • x - create u (lower v x) := by
  have e (i : Orb) : lower v (put i x) = conj (v i) • x - put i (lower v x) := by
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,car',smul_sub,
      sum_sub_distrib,smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true]
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,e,smul_sub,
    sum_sub_distrib,smul_smul,PiLp.inner_apply,RCLike.inner_apply,sum_smul]

theorem lower_house (u v : V Orb) (x : Space) :
    lower (v - ((2:ℂ)*⟪u,v⟫_ℂ) • u) x =
      lower v x - ((2:ℂ)*⟪v,u⟫_ℂ) • lower u x := by
  simp only [lower,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,map_sub,map_mul,
    inner_conj_symm,map_ofNat,LinearMap.sum_apply,LinearMap.smul_apply,sub_smul,
    sum_sub_distrib,smul_sum,smul_smul,LinearMap.sub_apply]

theorem lower_flip (u v : V Orb) (x : Space) :
    lower v (flipU u x) = flipU u (lower (v - ((2:ℂ)*⟪u,v⟫_ℂ) • u) x) := by
  rw [lower_house,flipU,flipU,map_sub,map_smul,mixed_car,skew_lower v u]
  simp only [map_sub,map_smul,twice0,smul_zero,sub_zero,map_neg]
  module

theorem compressed_flip {x : Space} {S : Finset Orb} {U : ℝ}
    (h : Compressed x S U) {u : V Orb} (hu : ‖u‖=1) (su : ∀ i, i ∉ S → u i = 0) :
    Compressed (flipU u x) S U := by
  intro v hv sv
  rw [lower_flip,flip_norm _ hu]
  apply h
  · have s := house u v hu
    rw [hv] at s
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp s
  intro i hi
  simp [sv i hi,su i hi]

#print axioms compressed_init
#print axioms compressed_axis
#print axioms compressed_flip
end CPair
