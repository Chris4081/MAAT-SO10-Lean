import FermionGeometry.Phi16
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
namespace Cost16
open scoped InnerProductSpace ComplexConjugate
open Fock16 Holes16 Phi16
set_option maxHeartbeats 4200000

def Cost (a b d e K L m r : ℝ) : Prop :=
  ∃ U R x P Q u w p q : ℝ, e=U+R ∧
    u^2=U ∧ w^2=R ∧ p^2=x ∧ q^2 ≤ L*b-x ∧ r^2 ≤ 4*(u*p+w*q)^2 ∧
    x ≤ b ∧ P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*(b-x) ∧ m ≤ P+Q+K

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T]
def rest (h x : E) := x-⟪h,x⟫_ℂ • h

theorem ortho (h x : E) (one : ‖h‖=1) : ⟪h,rest h x⟫_ℂ = 0 := by
  rw [rest,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,one]
  simp

theorem balance (h x : E) (one : ‖h‖=1) :
    ‖x‖^2 = ‖⟪h,x⟫_ℂ‖^2+‖rest h x‖^2 := by
  have orth : ⟪⟪h,x⟫_ℂ • h, rest h x⟫_ℂ = 0 := by rw [inner_smul_left,ortho h x one,mul_zero]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [norm_smul,one,mul_one,rest,add_sub_cancel] at e
  simpa only [pow_two,rest] using e

theorem dual_est [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] ℂ)
    {A : ℝ} (t : ∀ x, ‖T x‖^2 ≤ A * ‖x‖^2) (h x : E) (one : ‖h‖=1) :
    ∃ q : ℝ, q^2 ≤ A-‖T h‖^2 ∧
    ‖T x‖ ≤ ‖⟪h,x⟫_ℂ‖*‖T h‖+‖rest h x‖*q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let y := (InnerProductSpace.toDual ℂ E).symm (LinearMap.toContinuousLinearMap T)
  have yt (z : E) : ⟪y,z⟫_ℂ = T z :=
    congrArg (fun f : E →L[ℂ] ℂ => f z)
      ((InnerProductSpace.toDual ℂ E).apply_symm_apply (LinearMap.toContinuousLinearMap T))
  have p : ‖y‖^2 ≤ A := by
    have q := t y
    rw [← yt,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at q
    by_cases hn : y = 0
    · have hq := t h
      rw [one,one_pow,mul_one] at hq
      simpa [hn] using (sq_nonneg ‖T h‖).trans hq
    · apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hn) 2)
      linarith only [q]
  refine ⟨‖rest h y‖,?_,?_⟩
  · have b := balance h y one
    rw [← inner_conj_symm (𝕜:=ℂ) h y, RCLike.norm_conj,yt] at b
    linarith only [p,b]
  · have f : T x = ⟪h,x⟫_ℂ * T h + ⟪rest h y,rest h x⟫_ℂ := by
      rw [rest,inner_sub_left,inner_smul_left,
          ortho h x one,mul_zero,sub_zero,← yt x,← yt h,rest,inner_sub_right,inner_smul_right]
      ring
    rw [f]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,mul_comm ‖rest h x‖]
    exact add_le_add le_rfl (norm_inner_le_norm _ _)

def BF (B : Fin 4 → Out) (F : Fin 4 → Ext) : Ext := ∑ i, create (B i) (F i)
def r (J B : Fin 4 → Out) (e : Ext) := -2*(phi J B e).re

theorem bf_est (J B : Fin 4 → Out) (F : Fin 4 → Ext) (h : Ext)
    (one : ‖h‖=1) (hj : bmass J=1) :
    ‖⟪h,BF B F⟫_ℂ‖^2 ≤ (∑ i, ‖F i‖^2)*(bmass B-‖phi J B h‖^2) := by
  rw [← inner_conj_symm (𝕜:=ℂ) h _,RCLike.norm_conj,BF,sum_inner]
  simp_rw [ca]
  have n := (norm_sum_le Finset.univ (fun i => ⟪F i,lower (B i) h⟫_ℂ)).trans
    (Finset.sum_le_sum (fun i _ => norm_inner_le_norm (F i) (lower (B i) h)))
  refine ((pow_le_pow_left₀ (norm_nonneg _) n 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [both J B h one hj])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cost (J B : Fin 4 → Out) (F : Fin 4 → Ext) (h e : Ext) (a : ℂ)
    {L m K : ℝ} (one : ‖h‖=1) (hj : bmass J=1) (ln : 0 ≤ L)
    (spec : ∀ X : Ext, grade 4 X → ∑ i, ‖create (J i) X‖^2 ≤ L * ‖X‖^2)
    (top : m ≤ 2*‖a‖*‖⟪h,e⟫_ℂ‖+2*‖⟪h,BF B F⟫_ℂ‖+K) :
    Cost (‖a‖^2) (bmass B) (∑ i, ‖F i‖^2) (‖e‖^2) K L m (r J B e) := by
  obtain ⟨q,qb,qt⟩ := dual_est (phi J B) (cap J B ln spec) h e one
  refine ⟨_,_,_,_,_,‖⟪h,e⟫_ℂ‖,‖rest h e‖,‖phi J B h‖,q,balance h e one,rfl,rfl,rfl,qb,?_,?_,
    ?_,?_,top⟩
  · have sr := (Complex.abs_re_le_norm (phi J B e)).trans qt
    have ss := pow_le_pow_left₀ (abs_nonneg _) sr 2
    rw [sq_abs] at ss
    unfold r
    linarith only [ss]
  · linarith only [both J B h one hj, show 0 ≤ ∑ i, ‖lower (B i) h‖^2 from
      Finset.sum_nonneg fun _ _ => sq_nonneg _]
  · exact le_of_eq (by ring)
  · linarith only [bf_est J B F h one hj]

end Cost16
