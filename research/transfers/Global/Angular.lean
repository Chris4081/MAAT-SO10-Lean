import FermionGeometry.Blade16
import Holes.Complement
/-! Mixed third-sector Gram determinant. Both the exterior and contraction
    maps act on the same form before applying Cauchy–Schwarz. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

abbrev AngularSpace := EuclideanSpace ℂ (Finset Orb × Finset Orb)
def direct (x y : Space) : AngularSpace := WithLp.toLp 2 fun s => x s.1 * y s.2
def angularVector (x : Space) : AngularSpace := ∑ i, direct (take i x) (put i x)

theorem direct_inner (x y z w : Space) :
    ⟪direct x y,direct z w⟫_ℂ = ⟪x,z⟫_ℂ * ⟪y,w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change ⟪x s*y t,z s*w t⟫_ℂ = _
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem angular_term (b z : Space) (i j : Orb) :
    ⟪direct (take i b) (put i b),direct (take j z) (put j z)⟫_ℂ =
    (if i=j then ⟪take i b,take i z⟫_ℂ * ⟪b,z⟫_ℂ else 0) -
    ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ := by
  rw [direct_inner,adj,car',inner_sub_right,←ParticleHole.take_adj,mul_sub]
  split <;> simp_all

theorem angular_inner (b z : Space) (hz : grade 3 z) :
    ⟪angularVector b,angularVector z⟫_ℂ =
    3*(⟪b,z⟫_ℂ)^2 - ∑ i, ∑ j, ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ := by
  unfold angularVector
  rw [sum_inner]
  simp only [inner_sum,angular_term,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
    ←Finset.sum_mul,ParticleHole.inner_trace _ z hz]
  push_cast
  ring

theorem angular_norm {z : Space} (hz : grade 3 z) :
    ‖angularVector z‖^2 = 3*(‖z‖^2)^2 - ParticleHole.S z := by
  have t := angular_inner z z hz
  have e (i j : Orb) : ⟪take i z,take j z⟫_ℂ * ⟪take j z,take i z⟫_ℂ =
      (↑(‖ParticleHole.one z i j‖^2):ℂ) := by
    rw [ParticleHole.norm_cpl,ParticleHole.one,inner_conj_symm,mul_comm]
  simp only [e,←Complex.ofReal_sum,inner_self_eq_norm_sq_to_K] at t
  change (↑‖angularVector z‖:ℂ)^2 =
    3*((↑‖z‖:ℂ)^2)^2 - (↑(ParticleHole.S z):ℂ) at t
  exact_mod_cast t

theorem angular_pos {z : Space} (hz : grade 3 z) :
    0 ≤ 3*(‖z‖^2)^2 - ParticleHole.S z := by
  rw [←angular_norm hz]
  exact sq_nonneg _

theorem angular {b z : Space} (hb : grade 3 b) (hz : grade 3 z) :
    (3*(⟪b,z⟫_ℂ)^2 - ∑ i, ∑ j, ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ).re ^ 2 ≤
    (3*(‖b‖^2)^2-ParticleHole.S b)*(3*(‖z‖^2)^2-ParticleHole.S z) := by
  rw [←angular_inner b z hz,←angular_norm hb,←angular_norm hz,←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜:=ℂ) _ _)) 2

#print axioms angular
#print axioms angular_pos
end CPair
