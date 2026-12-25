import Orbit89.Mask
import Orbit89.Approx
import Orbit89.FlatSharp
import Orbit89.Unscale
import Orbit89.PhaseDistance

/- Quantitative lifting from a block polar deficit to an actual distance
   after a single U(10) action. No compactness or choice of spectral gap. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 CPair
set_option maxHeartbeats 4600000

theorem flat_distance (x : Space) (d : Fin 5 → ℝ) (hw : Alt (weighted d))
    (nd : ∀ i, 0 ≤ d i) (c : ℂ) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ∃ a : ℂ, ‖x - YangOrbit.representative a‖^2 ≤
      8*(‖x - c • T‖^2 + ‖c‖^2*(8/5*S^2 - ‖T‖^2)) := by
  intro S T
  let r : ℂ := 2*S/5
  let Y := YangOrbit.representative r
  have eq : YangOrbit.representative (c*r) = c • Y := by
    ext s : 1
    change (if s ∈ YangOrbit.blades then c*r else 0) =
      c * (if s ∈ YangOrbit.blades then r else 0)
    split <;> simp
  refine ⟨c*r,?_⟩
  rw [eq]
  have f : ‖T-Y‖^2 ≤ 7*(8/5*S^2 - ‖T‖^2) := flat_sharp d hw nd
  have b := mul_le_mul_of_nonneg_left f (sq_nonneg ‖c‖)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x (c • T) (c • Y)) 2
  rw [← smul_sub,norm_smul] at h
  linarith only [h,b,sq_nonneg (7*‖x-c • T‖-‖c‖*‖T-Y‖)]

def error (x : Space) := yangDeficit (shrink x) + FourCut.Vout x ^ 2

theorem scale_distance (x : Paper16.Input) :
    ∃ (U : Orbit16.Matrix10) (a : ℂ), Unitary16.Unitary U ∧
      ‖shrink (load x)‖^2 * ‖shrink (load (Cut16.move U x))-YangOrbit.representative a‖^2
        ≤ (110/3) * error (load x) := by
  let y := shrink (load x)
  let w := mask y
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,et,en⟩ := transport x w hw (mask_cross _) c
  obtain ⟨a,dist⟩ := flat_distance (shrink (load (Cut16.move U x))) d hd nd c
  rw [sw,et,en] at dist
  refine ⟨U,a,hu,?_⟩
  have k := mul_le_mul_of_nonneg_left dist (sq_nonneg ‖shrink (load x)‖)
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  linarith only [k,h]

theorem distance (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      ‖shrink (load x)‖^2 * (∑ i, ‖Cut16.move U x i - starState i‖^2)
        ≤ 1100/3 * error (load x) := by
  obtain ⟨U,a,hu,h⟩ := scale_distance x
  obtain ⟨c,q⟩ := unshrink5 (Cut16.move U x) a
  obtain ⟨V,hv,g⟩ := phase_distance _ ((Cut16.norm_preserved U hu x).trans unit) c
  refine ⟨comp V U,comp_unitary _ _ hv hu,?_⟩
  rw [move_comp]
  linarith only [h,mul_le_mul_of_nonneg_left q (sq_nonneg ‖shrink (load x)‖),
    mul_le_mul_of_nonneg_left g (sq_nonneg ‖shrink (load x)‖)]

theorem trivial_distance (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 2 := by
  obtain ⟨U,hu,h⟩ := phase_distance x unit 0
  rw [zero_smul,sub_zero,load_norm,unit,mul_one] at h
  exact ⟨U,hu,h⟩
end Orbit89
#check Orbit89.flat_distance
#print axioms Orbit89.flat_distance
#check Orbit89.scale_distance
#print axioms Orbit89.scale_distance
#check Orbit89.distance
#print axioms Orbit89.distance
#check Orbit89.trivial_distance
#print axioms Orbit89.trivial_distance
