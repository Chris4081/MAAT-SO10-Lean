import Mathlib.Tactic
noncomputable section
namespace Witness15
set_option maxHeartbeats 4200000

-- The coefficients below are independently derived from sparse coordinates
-- by verification/geometry/witness.py. The cut is fixed and need not be natural.
def purity (s : ℝ) :=
  64*s^2-5869444/136875*s+41074072111103/19184400000000 -
    (114009/45625)*Real.sqrt (s*(421/240000))
def mixed (s : ℝ) :=
  4*(0.1694-4*s)*0.0982+10192*(0.27145/146)*(0.1263/72)
def missed : ℝ := 3136*(0.27145/146)*(0.1263/72)
def score (s : ℝ) := 58+27*(4211/1875*s+405117269/1752000000)

theorem endpoints : 56/27 < purity (0.1694/120) ∧ purity (0.1694/104) < 56/27 := by
  have t : Real.sqrt (0.1694/120*(421/240000)) ≤ 0.0016 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have u : 0.0016 ≤ Real.sqrt (0.1694/104*(421/240000)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  unfold purity
  constructor <;> linarith only [t,u]

theorem existence : ∃ s ∈ Set.Icc (0.1694/120) (0.1694/104),
    purity s = 16*(7/54) ∧ 0 < s ∧ 0 ≤ 0.1694-104*s ∧
    0.097 < mixed s ∧ missed < 0.11*mixed s ∧ 64.32 < score s ∧ score s < 64.35 := by
  have cont : Continuous purity := by unfold purity;fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' (a:=0.1694/120) (b:=0.1694/104)
    (by norm_num) cont.continuousOn (show (56/27:ℝ) ∈ _ from ⟨endpoints.2.le,endpoints.1.le⟩)
  refine ⟨s,hs,?_⟩
  obtain ⟨lo,hi⟩ := hs
  unfold mixed missed score
  change purity s = 56/27 at eq
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [eq,lo,hi]

end Witness15
