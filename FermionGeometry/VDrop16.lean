import FermionGeometry.ZRows16
import FermionGeometry.YRows16
noncomputable section
namespace VDrop16
open Fock16 Slices16 DeletionFock16 VTest16
set_option maxHeartbeats 5000000
abbrev Probe := ZRows16.Probe

def r (X : Slices16.Field) (J : Probe) := proj J (fun i j => both X 1 4 (first i) (last j))
def z (X : Slices16.Field) (J : Probe) := CFFock16.z B J (Blocks16.F X) (Blocks16.C X)
def y (X : Slices16.Field) :=
  CFFock16.y B (Blocks16.C X) (row X ∅) (CFFock16.ff (Blocks16.F X))
def eta (X : Slices16.Field) := CFFock16.eta B (Blocks16.C X) (row X ∅)

theorem mixed (X : Slices16.Field) (J : Probe) (hJ : CF16.mass B J = 1) (D : CF16.Basis4 U) :
    CF16.Mixed (mass first X 2) (mass first X 3) (mass first X 4) (CF16.top D J)
      (z X J) (eta X) := by
  rw [Blocks16.mass_C,Blocks16.mass_F,Blocks16.mass_E]
  exact CFFock16.raw B D J (Blocks16.F X) (Blocks16.C X) (row X ∅) hJ (Blocks16.C_skew X)

theorem del (X : Slices16.Field) (J : Probe) (hJ : CF16.mass B J = 1) :
    ∃ y' : ℝ, (0.312*r X J+0.897*z X J)^2+2*y'^2 ≤
        (High15.I (mass first X 1) (mass first X 2) (mass first X 3) (mass first X 4))^2/4 ∧
        y X ≤ y'+0.8339*eta X := by
  refine ⟨_,?_,CFFock16.tri B (Blocks16.C X) (row X ∅) (CFFock16.ff (Blocks16.F X))⟩
  have t := cap J hJ (fun i j => coeff (scaled first X) (first i) (last j))
  rw [ZRows16.projection_scaled,ZRows16.physical] at t
  have s := scaled_split X
  rw [YRows16.physical_scaled] at s
  exact (add_le_add t le_rfl).trans s

theorem packet (X : Slices16.Field) :
    ∃ J : Probe, CF16.mass B J = 1 ∧ vn X = (r X J+z X J)^2 ∧
    yn X = (y X)^2 ∧ 0 ≤ y X := by
  obtain ⟨J,hJ,h,_⟩ := test (fun i j => coeff X (first i) (last j))
  rw [ZRows16.projection,ZRows16.physical] at h
  refine ⟨J,hJ,?_,YRows16.physical X,Real.sqrt_nonneg _⟩
  change r X J+z X J = Real.sqrt (vn X) at h
  rw [h,Real.sq_sqrt (by unfold vn;positivity)]

end VDrop16
