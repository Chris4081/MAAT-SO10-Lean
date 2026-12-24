import Hessian.Projector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Local conjugation of the fixed block projector. Working entry by entry
    makes the construction independent of a choice of matrix norm. -/
noncomputable section
namespace MovingTrace
open Filter Matrix
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3200000

theorem smoothDet (S : ℝ → Mat ι)
    (h : ∀ i j, ContDiffAt ℝ ω (fun r => S r i j) 0) :
    ContDiffAt ℝ ω (fun r => (S r).det) 0 := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

theorem smoothInv (S : ℝ → Mat ι)
    (h : ∀ i j, ContDiffAt ℝ ω (fun r => S r i j) 0) (s : S 0 = 1) (i j : ι) :
    ContDiffAt ℝ ω (fun r => (S r)⁻¹ i j) 0 := by
  have n : (S 0).det ≠ 0 := by rw [s,Matrix.det_one]; exact one_ne_zero
  have g : ContDiffAt ℝ ω (fun r => (S r).adjugate i j) 0 := by
    simp only [Matrix.adjugate_apply]
    apply smoothDet (fun r => (S r).updateRow j (Pi.single i 1))
    intro a b
    by_cases v : a=j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne v]
      exact h a b
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((smoothDet S h).inv n).mul g

omit [DecidableEq ι] in
theorem smoothPair (A B : ℝ → Mat ι)
    (a : ∀ i j, ContDiffAt ℝ ω (fun r => A r i j) 0)
    (b : ∀ i j, ContDiffAt ℝ ω (fun r => B r i j) 0) (i j : ι) :
    ContDiffAt ℝ ω (fun r => (A r * B r) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (a i k).mul (b k j)

theorem proj_idem (u : Finset ι) : proj u * proj u = proj u := by
  ext i j : 1
  by_cases h : i=j
  · subst j
    by_cases hi : i ∈ u <;> simp [proj,hi]
  · simp [proj,h]

theorem construct (u : Finset ι) (S B T : ℝ → Mat ι)
    (h : ∀ i j, ContDiffAt ℝ ω (fun r => S r i j) 0) (s : S 0 = 1)
    (e : ∀ᶠ r in 𝓝 (0:ℝ), T r*S r=S r*B r ∧ B r*proj u=proj u*B r) :
    ∃ P : ℝ → Mat ι, P 0 = proj u ∧ Follows P T ∧
      ∀ᶠ r in 𝓝 (0:ℝ), P r = S r * proj u * (S r)⁻¹ := by
  let P (r : ℝ) := S r * proj u * (S r)⁻¹
  have g : ∀ i j, ContDiffAt ℝ ω (fun r => P r i j) 0 :=
    smoothPair (fun r => S r * proj u) (fun r => (S r)⁻¹)
      (smoothPair S (fun _ => proj u) h (fun _ _ => contDiffAt_const)) (smoothInv S h s)
  have f : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, ContDiffAt ℝ ω (fun r => P r i j) r :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (g i j).eventually (by simp)
  have n : (S 0).det ≠ 0 := by rw [s,Matrix.det_one]; exact one_ne_zero
  have inv : ∀ᶠ r in 𝓝 (0:ℝ), IsUnit (S r).det := by
    filter_upwards [(smoothDet _ h).continuousAt.eventually_ne n] with r hr
    exact isUnit_iff_ne_zero.mpr hr
  refine ⟨P,by simp [P,s],?_,Eventually.of_forall fun _ => rfl⟩
  unfold Follows
  filter_upwards [e,f,inv] with r hr fr ir
  have idl := Matrix.nonsing_inv_mul (S r) ir
  have idr := Matrix.mul_nonsing_inv (S r) ir
  have aux : (S r)⁻¹ * T r = B r * (S r)⁻¹ := by
    calc
      _ = (S r)⁻¹ * (T r * S r) * (S r)⁻¹ := by rw [mul_assoc, mul_assoc (T r),idr,mul_one]
      _ = _ := by rw [hr.1,← mul_assoc,idl,one_mul]
  refine ⟨⟨Matrix.of fun i j => deriv (fun w => P w i j) r,?_⟩,?_,?_⟩
  · exact fun i j => ((fr i j).differentiableAt (by simp)).hasDerivAt
  · unfold P
    rw [mul_assoc,←mul_assoc (S r)⁻¹,←mul_assoc (S r)⁻¹,idl,one_mul,
      ←mul_assoc, mul_assoc (S r),proj_idem]
  · unfold P
    rw [←mul_assoc,←mul_assoc,hr.1,mul_assoc (S r) (B r),hr.2,mul_assoc (S r),
      mul_assoc (proj u),←aux,mul_assoc,mul_assoc]

#print axioms construct
end MovingTrace
