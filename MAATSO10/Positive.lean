import MAATSO10.Tangent
noncomputable section
namespace MAAT
open scoped Matrix

lemma V_change (g : Rotation) (hg : g*gᵀ = 1) (v a b l : ℝ) (x : Four) :
    V v a b l (changeAxes g x) = V v a b l x := by
  rw [V,V,oN _ hg,oP _ hg,oC _ hg]

theorem change_hess (g : Rotation) (hg : g*gᵀ = 1) (v a b l : ℝ) (x y : Four) :
    Hess (V v a b l) (changeAxes g x) (fun _ => changeAxes g y) =
      Hess (V v a b l) x (fun _ => y) := by
  have hf := poly_smooth (DegreeLE.potential v a b l)
  have he : V v a b l ∘ line (changeAxes g x) (changeAxes g y) = V v a b l ∘ line x y := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,line,line,← change_scale,
        ← change_add,V_change g hg]
  rw [← line_hessian hf,← line_hessian hf,he]

theorem uniform_normal {v a b l : ℝ} (h : Conditions v a b l) :
    NormalBound v a b l := by
  have hv := h.1
  refine ⟨2*v^2*minimumCurv a b l,mul_pos (by positivity) (minimum_pos h),?_⟩
  intro x y t ht hn hy
  obtain ⟨g,m⟩ := hn.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ v := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest h.1 hn hg
  rw [line,change_add,change_scale,he] at hc
  rw [← change_hess g hg,he]
  let Y := changeAxes g y
  let Z := Y - Y first • unitBlade
  have hz : Z first = 0 := by simp [Z,unit_single]
  have ang : AngularOnly Z := angular_projection h.1 ht (Y := Y) hc
  have hr : Y first • unitBlade + Z = Y := by unfold Z; abel
  have norm : N (Y first • unitBlade + Z) = 1 := by rw [hr,oN _ hg,hy]
  have answer := reference_bound h hz ang _ norm
  rw [hr] at answer
  exact answer
theorem local_orbit {v a b l : ℝ} (h : Conditions v a b l) :
    LocalOrbit v a b l := local_of_normal h (uniform_normal h)
end MAAT
