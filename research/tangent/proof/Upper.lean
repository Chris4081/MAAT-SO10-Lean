import Mixed
import Occupations
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def ceilingMass (x : Input) (k : ℝ) (j : Fin 210) :=
  min (bladeWeight x k j - (1-k/9) * exchangeMass x j)
    (2 + 2*‖x j‖^2 + exchangeMass x j - occSum x (numbering j).val)

def estimate (x : Input) (k : ℝ) (j : Fin 210) :=
  2*disjointMass x j * (5/6 * outsideMass x j * ceilingMass x k j -
    bladeWeight x k j * ‖x j‖^2 * (25/27 + netCharge x k j + rowReserve x j))
    - 5/3*‖best x k j‖^2

theorem ceiling_valid (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    2*disjointMass x j ≤ ceilingMass x k j :=
  le_min (le_sub_iff_add_le.mpr (exchange_test x n p mx dg k s j)) (geometry x n j)

theorem estimate_gap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    estimate x k j - floorCost x k j =
    5/3*disjointMass x j * outsideMass x j * (ceilingMass x k j - 2*disjointMass x j) := by
  have t := (Ten.equalities x k (of_slope x n p dg k s) j).2
  rw [estimate,floorCost,allowance,t]
  ring

theorem upper (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    floorCost x k j ≤ estimate x k j := by
  have a : 0 ≤ disjointMass x j := by rw [←mask_disjoint];exact sq_nonneg _
  have b : 0 ≤ outsideMass x j := by
    linarith only [maskedFormNorm x j,sq_nonneg ‖maskedForm x (allowedPairs j)‖]
  apply sub_nonneg.mp
  rw [estimate_gap x n p dg k s]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (ceiling_valid x n p dg mx k s j))

theorem below (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    floorCost x k j ≤ 0 ↔ ∃ c : Mix, ∃ z : ℂ, budgetLeft x k j c z ≤ 0 := by
  have m := minimum x n p dg k s j
  constructor
  · intro h
    obtain ⟨c,z,e⟩ := m.1
    exact ⟨c,z,e.le.trans h⟩
  · rintro ⟨c,z,h⟩
    exact (m.2 ⟨c,z,rfl⟩).trans h

theorem known_slope (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) : Slope x (orbitalK x) := by
  have lo := mx starState star_data.1.1 star_data.1.2.1
  have q : 89 ≤ 972*P₂ x := by linarith only [lo,star_data.2]
  obtain ⟨k,⟨s,_⟩,_⟩ := regular_price x n p (by linarith only [q]) (critical x n p mx)
  rwa [read_k x n dg (score_positive x n p (by linarith only [q])) k
    (of_slope x n p dg k s)]

theorem is_tight (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (mx : Ten.Maximal x) (j : Fin 210)
    (b : 0 < bladeWeight x (orbitalK x) j) (a : 0 < ‖x j‖^2) :
    floorCost x (orbitalK x) j ≤ 0 ↔
      972*P₂ x = 89 ∧ bladeResidual x (orbitalK x) j ∈ plane x j := by
  have s := known_slope x n p dg mx
  have lo := mx starState star_data.1.1 star_data.1.2.1
  have q : 89 ≤ 972*P₂ x := by linarith only [lo,star_data.2]
  constructor
  · intro h
    obtain ⟨c,z,v⟩ := (below x n p dg _ s j).mp h
    have e := le_antisymm (one_pivot x n p dg _ s j b a c z v) q
    have d := minimum_distance x n p dg _ s j
    rw [e,sub_self,zero_div,mul_zero,zero_add] at d
    have t : ‖bladeResidual x (orbitalK x) j - best x (orbitalK x) j‖^2 = 0 := by
      linarith only [d,h,sq_nonneg ‖bladeResidual x (orbitalK x) j - best x (orbitalK x) j‖]
    refine ⟨e,?_⟩
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp t))]
    exact ((plane x j).orthogonalProjection _).property
  · rintro ⟨e,v⟩
    obtain ⟨⟨c,z⟩,d⟩ := v
    change combined x j c z = bladeResidual x (orbitalK x) j at d
    apply (below x n p dg _ s j).mpr
    refine ⟨c,z,?_⟩
    rw [ledger x n p dg _ s j c z,e,d,sub_self]
    norm_num

end SevenAudit
#check SevenAudit.ceiling_valid
#print axioms SevenAudit.ceiling_valid
#check SevenAudit.estimate_gap
#print axioms SevenAudit.estimate_gap
#check SevenAudit.upper
#print axioms SevenAudit.upper
#check SevenAudit.below
#print axioms SevenAudit.below
#check SevenAudit.known_slope
#print axioms SevenAudit.known_slope
#check SevenAudit.is_tight
#print axioms SevenAudit.is_tight
