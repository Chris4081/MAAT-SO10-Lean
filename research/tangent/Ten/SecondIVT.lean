import Ten.Equations

/- A nonsingular level has nearby points with a prescribed tangent.
   It suffices to find one point in an arbitrary open positivity
   neighborhood, so there is no need to choose a smooth branch. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Filter
open scoped Topology
set_option maxHeartbeats 6500000

theorem corrected_positive (C G : ℝ × ℝ → ℝ) (c : Continuous C) (g : Continuous G)
    (a : ℝ) (lin : ∀ s, C (0,s) = s-a) (pos : 0 < G (0,a)) :
    ∃ r s : ℝ, 0 < r ∧ C (r,s) = 0 ∧ 0 < G (r,s) := by
  obtain ⟨δ,pδ,ball⟩ := Metric.mem_nhds_iff.mp
    ((g.continuousAt (x:=(0,a))).preimage_mem_nhds (Ioi_mem_nhds pos))
  let l := a - δ/2
  let u := a + δ/2
  have lu : l ≤ u := by unfold l u; linarith
  have cl : Continuous (fun r : ℝ => C (r,l)) := c.comp (continuous_id.prodMk continuous_const)
  have cu : Continuous (fun r : ℝ => C (r,u)) := c.comp (continuous_id.prodMk continuous_const)
  have lo : ∀ᶠ r in 𝓝 (0:ℝ), C (r,l) < 0 :=
    (cl.continuousAt (x:=0)).eventually (gt_mem_nhds (by dsimp; rw [lin]; unfold l;linarith))
  have hi : ∀ᶠ r in 𝓝 (0:ℝ), 0 < C (r,u) :=
    (cu.continuousAt (x:=0)).eventually (lt_mem_nhds (by dsimp; rw [lin]; unfold u;linarith))
  have small : ∀ᶠ r in 𝓝 (0:ℝ), dist r 0 < δ := Metric.ball_mem_nhds _ pδ
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ C (r,l) < 0 ∧ 0 < C (r,u) ∧ dist r 0 < δ := by
    exact (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((lo.and (hi.and small)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,pr,hl,hu,dr⟩ := ev.exists
  have cr : Continuous (fun s : ℝ => C (r,s)) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨s,⟨ls,su⟩,eq⟩ := intermediate_value_Icc lu cr.continuousOn
    (show (0:ℝ) ∈ Set.Icc (C (r,l)) (C (r,u)) from ⟨hl.le,hu.le⟩)
  refine ⟨r,s,pr,eq,ball (show (r,s) ∈ Metric.ball (0,a) δ from ?_)⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨dr,?_⟩
  change dist s a < δ
  rw [Real.dist_eq,abs_lt]
  unfold l at ls
  unfold u at su
  constructor <;> linarith

end Ten
#check Ten.corrected_positive
#print axioms Ten.corrected_positive
