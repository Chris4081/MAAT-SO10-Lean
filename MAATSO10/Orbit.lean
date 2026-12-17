import MAATSO10.Action
import MAATSO10.Cayley
import MAATSO10.Support
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

theorem on_orbit {v : ℝ} {Y : Four} (h : Orbit v Y) :
    N Y = v^2 ∧ C Y = 0 ∧ P Y = 0 := by
  obtain ⟨_,m⟩ := h
  obtain ⟨n,c,p⟩ := invariant_data m
  rw [n,c,p]
  exact reference_data v

theorem unit_pull (g : Rotation) (Z : Four) :
    (op unitBlade * op unitBlade * pull g Z).trace = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change (op unitBlade * op unitBlade * pull g Z) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · rw [h,pull_diag,mul_zero]
  by_cases hs : i = j.swap
  · rw [hs,pull_swap,pull_diag,neg_zero,mul_zero]
  rw [op_sq,unitBlade,gram_cast,gram_ok unitRows_valid,diagonal_support i j (Ne.symm h) hs,
      Int.cast_zero,zero_mul]

theorem orbit_dc {v : ℝ} {X : Four} (h : Orbit v X) : fderiv ℝ C X = 0 := by
  obtain ⟨g,m⟩ := h
  ext Z
  rw [cubic_derivative,m.2.2,conj_mul (lift_orth m.1),
    mul_assoc (liftPair g * _) _ (op Z),Matrix.trace_mul_comm (liftPair g * _),
    ← mul_assoc,Matrix.trace_mul_comm _ (op (X₀ v) * op (X₀ v))]
  change 3/8 * (op (X₀ v) * op (X₀ v) * pull g Z).trace = 0
  simp only [X₀,op_scale,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    unit_pull,smul_zero,mul_zero]

theorem orbit_jet (v a b l K : ℝ) {X : Four} (h : Orbit v X) :
    SameJet 3 (Vhat v a b l K) (V v a b l) X :=
  cubic_match v a b l K (on_orbit h).2.1 (orbit_dc h)

theorem reference_jet (v a b l K : ℝ) :
    SameJet 3 (Vhat v a b l K) (V v a b l) (X₀ v) := orbit_jet v a b l K (reference_mem v)

theorem orbit_zero (v a b l K : ℝ) {X : Four} (h : Orbit v X) :
    Vhat v a b l K X = 0 := by
  obtain ⟨hn,hc,hp⟩ := on_orbit h
  simp [Vhat,V,hn,hc,hp]
end MAAT
