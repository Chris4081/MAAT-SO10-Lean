import FermionGeometry.Blocks16
import FermionGeometry.CFFock16
import FermionGeometry.Enum16
import FermionGeometry.PairFlip16
noncomputable section
namespace YRows16
open Slices16 Fock16 DeletionFock16 Factor16
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000
abbrev b := Blocks16.B
def yform (X : Slices16.Field) :=
  (2:ℂ) • CF16.ce (pair (row X ∅)) (Blocks16.C X) + CFFock16.ff (Blocks16.F X)

theorem yform_apply (X : Slices16.Field) (k l : Fin 4) (hlt : k < l) :
    yform X (b k) (b l) = 2*pair (row X ∅) (row X {k,l}) +
      (pair (row X {k}) (row X {l}) - pair (row X {l}) (row X {k})) := by
  change 2*pair (row X ∅) (Blocks16.C X (b k) (b l)) +
    (pair (Blocks16.F X (b k)) (Blocks16.F X (b l)) -
      pair (Blocks16.F X (b l)) (Blocks16.F X (b k))) = _
  rw [Blocks16.C_apply,if_pos hlt,Blocks16.F_apply,Blocks16.F_apply]

theorem yform_skew (X : Slices16.Field) : CF16.skew (yform X) := by
  intro u v
  let W := CF16.ce (pair (row X ∅)) (Blocks16.C X)
  let Z := CFFock16.ff (Blocks16.F X)
  change 2 * W u v + Z u v = -(2 * W v u + Z v u)
  have sw : CF16.skew W := CF16.ce_skew _ (Blocks16.C_skew X)
  have sz : CF16.skew Z := CF16.jf_skew _ _ _
  rw [sw u v,sz u v]
  ring

theorem entry01 (X : Slices16.Field) :
    coeff X (first 0) (first 1) = yform X (b 2) (b 3) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {2,3}) (row X ∅)]
  ring

theorem entry02 (X : Slices16.Field) :
    coeff X (first 0) (first 2) = -yform X (b 1) (b 3) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {1,3}) (row X ∅)]
  ring

theorem entry03 (X : Slices16.Field) :
    coeff X (first 0) (first 3) = yform X (b 1) (b 2) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {1,2}) (row X ∅)]
  ring

theorem entry12 (X : Slices16.Field) :
    coeff X (first 1) (first 2) = yform X (b 0) (b 3) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {0,3}) (row X ∅)]
  ring

theorem entry13 (X : Slices16.Field) :
    coeff X (first 1) (first 3) = -yform X (b 0) (b 2) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {0,2}) (row X ∅)]
  ring

theorem entry23 (X : Slices16.Field) :
    coeff X (first 2) (first 3) = yform X (b 0) (b 1) := by
  rw [yform_apply _ _ _ (by decide),coeff,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,sg]
  rw [flip6 (row X {0,1}) (row X ∅)]
  ring

theorem physical (X : Slices16.Field) :
    yn X = (CFFock16.y b (Blocks16.C X) (row X ∅) (CFFock16.ff (Blocks16.F X)))^2 := by
  change _ = (Real.sqrt (CF16.sq b (yform X)))^2
  rw [Real.sq_sqrt (by unfold CF16.sq;positivity),CF16.split b (yform_skew X)]
  unfold yn CF16.pp CF16.mm
  simp only [Finset.sum_filter,Fin.sum_univ_four]
  simp (config := {decide := true}) only [entry01,entry02,entry03,entry12,entry13,entry23,
    if_true,if_false,norm_neg]
  ring

theorem physical_scaled (X : Slices16.Field) :
    yn (scaled first X) = (CFFock16.yp b (Blocks16.C X) (row X ∅) (CFFock16.ff (Blocks16.F X)))^2 := by
  rw [physical,Blocks16.C_scaled,Blocks16.E_scaled,Blocks16.F_scaled,CFFock16.scaled_y]

end YRows16
