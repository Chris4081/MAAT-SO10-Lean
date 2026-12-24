import BFProj.Packet
import Holes.Dual

/-! Hodge complementation for the compressed two-form product.
Only a separating functional is needed, not a basis of singular vectors. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 ParticleHole
open DeletionFock16 (pair pair_formula phase_sq)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

theorem pair_dual (v w : Ext) : pair (dual v) w = ⟪v,w⟫_ℂ := by
  let e : Finset (Fin 6) ≃ Finset (Fin 6) :=
    ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  rw [PiLp.inner_apply,pair_formula]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [e, Equiv.coe_fn_mk,dual_at,RCLike.inner_apply,← mul_assoc,phase_sq,one_mul]
  ring

theorem dual_norm (v : Ext) : ‖dual v‖ = ‖v‖ := by
  have eq := dual_inner v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at eq
  have e : ‖dual v‖ ^ 2 = ‖v‖ ^ 2 := by
    change (↑‖dual v‖ : ℂ)^2 = (↑‖v‖ : ℂ)^2 at eq
    exact_mod_cast eq
  nlinarith only [e,norm_nonneg (dual v),norm_nonneg v]

theorem dual_lower (v : Ext) (u : Out) :
    lower u (dual v) = dual (create u v) := by
  ext s : 1
  simp only [create,lower,LinearMap.sum_apply,LinearMap.smul_apply,
    eval_sum,PiLp.smul_apply,dual_take,dual_at,map_sum,map_mul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms pair_dual
#print axioms dual_lower
end BFProj
