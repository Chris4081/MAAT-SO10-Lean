import Hessian.Occupation

/-! An actual analytic crossing of stationary pair solutions near the
certified root. This proof uses neither interval continuation nor an
assumption that a stationary branch exists. -/
noncomputable section
namespace BranchTransfer
open PairBox Filter
open scoped Topology ContDiff
set_option maxHeartbeats 4200000

def diffValue (z : ℝ → X) (r : ℝ) :=
  value (plus (z r)) - value (minus (z r))

def Data (z : ℝ → X) (r : ℝ) : Prop :=
  AnalyticAt ℝ z r ∧ Stationary (z r) ∧ Chart (z r) ∧ z r 18 = r ∧
  HasDerivAt (fun s => value (minus (z s))) (z r 9/18) r ∧
  HasDerivAt (fun s => value (plus (z s))) (z r 17/18) r ∧
  0.006820618 < deriv (diffValue z) r ∧ deriv (diffValue z) r < 0.006820642

theorem nearby_data (l : ℝ) (z : ℝ → X) (dz : ContDiffAt ℝ ω z l)
    (h : ∀ᶠ r in 𝓝 l, Stationary (z r) ∧ Chart (z r) ∧ z r 18 = r) :
    ∀ᶠ r in 𝓝 l, Data z r := by
  filter_upwards [h,eventually_eventually_nhds.mpr h,dz.eventually (by simp)] with r hr near hd
  obtain ⟨yu,du⟩ := diff_path hd minus_smooth
  obtain ⟨yv,dv⟩ := diff_path hd plus_smooth
  have dm := slope (z r 7) (z r 8) (z r 9) du (by
    filter_upwards [near] with s hs
    have e := hs.1.1
    rw [hs.2.2] at e
    exact e) hr.1.2.2.1
  have dp := slope (z r 15) (z r 16) (z r 17) dv (by
    filter_upwards [near] with s hs
    have e := hs.1.2.1
    rw [hs.2.2] at e
    exact e) hr.1.2.2.2
  have step : HasDerivAt (diffValue z) (z r 17/18 - z r 9/18) r := dp.sub dm
  refine ⟨hd.analyticAt,hr.1,hr.2.1,hr.2.2,dm,dp,?_⟩
  rw [step.deriv]
  obtain ⟨_,_,_,_,hm,hm',hp,hp',_⟩ := hr.2.1
  constructor <;> linarith only [hm,hm',hp,hp']

theorem data_order {z : ℝ → X} {a b : ℝ}
    (d : ∀ r ∈ Set.Ioo a b, Data z r) :
    StrictMonoOn (diffValue z) (Set.Ioo a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
  · intro r hr
    obtain ⟨_,_,_,_,dm,dp,_⟩ := d r hr
    exact (dp.sub dm).continuousAt.continuousWithinAt
  · intro r hr
    exact lt_trans (by norm_num) (d r (interior_subset hr)).2.2.2.2.2.2.1

theorem crossing :
    ∃ (l a b : ℝ) (z : ℝ → X),
      2.56204556485920824162892578 < l ∧ l < 2.56204556485920824162892580 ∧
      a < l ∧ l < b ∧
      (∀ r ∈ Set.Ioo a b, Data z r) ∧
      (∀ r ∈ Set.Ioo a b,
        (value (minus (z r)) = value (plus (z r)) ↔ r = l) ∧
        (r < l → value (plus (z r)) < value (minus (z r))) ∧
        (l < r → value (minus (z r)) < value (plus (z r)))) := by
  obtain ⟨l,z,dz,h,eq⟩ := local_branches
  have near := nearby_data l z dz h
  obtain ⟨a,b,hl,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have loc := h.self_of_nhds
  obtain ⟨_,_,lo,hi,_⟩ := loc.2.1
  rw [loc.2.2] at lo hi
  have all : ∀ r ∈ Set.Ioo a b, Data z r := fun _ h => d h
  have mono := data_order all
  have root : diffValue z l = 0 := by simp [diffValue,eq]
  refine ⟨l,a,b,z,lo,hi,hl.1,hl.2,all,?_⟩
  intro r hr
  refine ⟨⟨fun h => mono.injOn hr hl (by rw [root];simp [diffValue,h]), ?_⟩,?_,?_⟩
  · rintro rfl
    exact eq
  · intro lt
    have low := mono hr hl lt
    rw [root] at low
    exact sub_neg.mp low
  · intro lt
    have high := mono hl hr lt
    rw [root] at high
    exact sub_pos.mp high

end BranchTransfer

#print axioms BranchTransfer.crossing
