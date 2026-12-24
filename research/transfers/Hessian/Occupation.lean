import Hessian.Path

/-! Local reparametrization by the actual occupation. If its derivative
were zero, the two constrained values would both have zero derivative,
contradicting the prescribed change of their difference. -/
noncomputable section
namespace BranchTransfer
open PairBox Filter
open scoped Topology ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000

theorem minus_smooth : ContDiff ℝ ω minus := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [minus] <;> exact contDiff_apply ℝ ℝ _

theorem plus_smooth : ContDiff ℝ ω plus := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [plus] <;> exact contDiff_apply ℝ ℝ _

theorem diff_path {z : ℝ → X} {r : ℝ} (dz : ContDiffAt ℝ ω z r)
    {f : X → PairAmp} (cf : ContDiff ℝ ω f) :
    ∃ y, diffAt (f ∘ z) y r := by
  let v (i : Fin 10) := fun s => f (z s) i
  refine ⟨fun i => deriv (v i) r,?_⟩
  intro i
  have d : ContDiffAt ℝ ω (v i) r :=
    ((contDiff_apply ℝ ℝ i).comp cf).contDiffAt.comp r dz
  exact (d.differentiableAt (by simp)).hasDerivAt

def occ (z : ℝ → X) (r : ℝ) := z r 18

theorem invertible_occupation (z : ℝ → X) (dz : ContDiffAt ℝ ω z 0)
    (h : ∀ᶠ r in 𝓝 (0:ℝ), Stationary (z r) ∧ Chart (z r) ∧
        10^144 * ((W (minus (z r)) - W (plus (z r))) / 4) = r) :
    deriv (occ z) 0 ≠ 0 := by
  have ds : ContDiffAt ℝ ω (occ z) 0 :=
    (contDiff_apply ℝ ℝ (18 : Fin 19)).contDiffAt.comp 0 dz
  have d := (ds.differentiableAt (by simp)).hasDerivAt
  obtain ⟨y,dy⟩ := diff_path dz minus_smooth
  obtain ⟨v,dv⟩ := diff_path dz plus_smooth
  have ha := envelope d (z 0 7) (z 0 8) (z 0 9) dy
    (h.mono fun _ hr => hr.1.1) h.self_of_nhds.1.2.2.1
  have hb := envelope d (z 0 15) (z 0 16) (z 0 17) dv
    (h.mono fun _ hr => hr.1.2.1) h.self_of_nhds.1.2.2.2
  intro bad
  rw [bad,mul_zero] at ha hb
  have l := ((ha.sub hb).const_mul (9*10^144)).congr_of_eventuallyEq
    (f₁ := fun s => s) (by
      filter_upwards [h] with r hr
      simp only [Function.comp_apply,Pi.sub_apply,value]
      linear_combination -hr.2.2)
  have f := l.unique (hasDerivAt_id' 0)
  norm_num at f

/-- Two analytic stationary states parameterized by L near a common crossing.
The neighborhood is open and has no numerical radius in the conclusion. -/
theorem local_branches :
    ∃ (l : ℝ) (z : ℝ → X),
      ContDiffAt ℝ ω z l ∧
      (∀ᶠ r in 𝓝 l, Stationary (z r) ∧ Chart (z r) ∧ z r 18 = r) ∧
      value (minus (z l)) = value (plus (z l)) := by
  obtain ⟨q,cq,h⟩ := analytic_path
  have dc : ContDiffAt ℝ ω (occ q) 0 :=
    (contDiff_apply ℝ ℝ (18 : Fin 19)).contDiffAt.comp 0 cq
  have e := invertible_occupation q cq h
  have d := (dc.differentiableAt (by simp)).hasDerivAt
  obtain ⟨g,cg,h0,inv⟩ := local_inverse dc d.hasFDerivAt (by
    intro v hv
    change v * deriv (occ q) 0 = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_right e)
  have tend : Tendsto g (𝓝 (occ q 0)) (𝓝 0) := by
    simpa only [h0] using cg.continuousAt.tendsto
  refine ⟨occ q 0, q ∘ g, ?_, ?_, ?_⟩
  · exact (show ContDiffAt ℝ ω q (g (occ q 0)) by rw [h0]; exact cq).comp _ cg
  · filter_upwards [tend.eventually h,inv] with r hr eq
    exact ⟨hr.1,hr.2.1,eq⟩
  · simp only [Function.comp_apply,h0,value]
    have w := (mul_eq_zero.mp h.self_of_nhds.2.2).resolve_left (by norm_num)
    linarith only [w]

end BranchTransfer

#print axioms BranchTransfer.local_branches
