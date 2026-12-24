import FermionGeometry.Orbit16
import FermionGeometry.Compress16
import FermionGeometry.Cases16
/-! Unitary changes of the orbital frame. The masses and the C-square
    projection are tested after the change. The purities refer to the original x. -/
noncomputable section
namespace Cut16
open Orbit16 Purity16 Paper16
set_option maxHeartbeats 4200000
def move (U : Matrix10) (x : Input) : Input :=
  compress (Unitary16.act U (tensor (load x)))

theorem transform (U : Matrix10) (x : Input) :
    tensor (load (move U x)) = Unitary16.act U (tensor (load x)) :=
  tensor_compress _ (alternating _ _ (tensor_alt _))

theorem norm_preserved (U : Matrix10) (hu : Unitary16.Unitary U) (x : Input) :
    ∑ i, ‖move U x i‖^2 = ∑ i, ‖x i‖^2 := by
  rw [← load_norm,← tensor_norm _ (load_grade _),transform,Unitary16.norm_eq U hu,
    tensor_norm _ (load_grade _),load_norm]

theorem unchanged (U : Matrix10) (hu : Unitary16.Unitary U) (x : Input) :
    P₁ (move U x) = P₁ x ∧ P₂ (move U x) = P₂ x := by
  unfold P₁ P₂
  rw [transform]
  exact ⟨pure_eq U hu _ 1 (by decide),pure_eq U hu _ 2 (by decide)⟩

def Center (w : Input) : Prop :=
  mass w 0 = 0.33465 ∧ mass w 1 = 0.1694 ∧ mass w 2 = 0.27145 ∧
  mass w 3 = 0.1263 ∧ mass w 4 = 0.0982

def InBox (w : Input) : Prop :=
  mass w 0 ≤ 0.33469 ∧ mass w 1 ≤ 0.16944 ∧ mass w 2 ≤ 0.27149 ∧
  mass w 3 ≤ 0.12634 ∧ mass w 4 ≤ 0.09824

theorem at_center (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (U : Matrix10) (hu : Unitary16.Unitary U) (h : Center (move U x)) :
    (K (move U x) ≤ mass (move U x) 2 → 972*P₂ x ≤ 90.982606) ∧
    (91 ≤ 972*P₂ x → 1.00132*mass (move U x) 2 < K (move U x)) := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨p1,p2⟩ := unchanged U hu x
  have n := (norm_preserved U hu x).trans unit
  rw [← p2]
  exact ⟨center _ n (p1.trans p) a b c d e,necessary _ n (p1.trans p) a b c d e⟩

theorem one_cut (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : ∃ U : Matrix10, Unitary16.Unitary U ∧ InBox (move U x) ∧
      K (move U x) ≤ mass (move U x) 2) :
    972*P₂ x ≤ 90.99914 := by
  obtain ⟨U,hu,⟨a,b,c,d,e⟩,pr⟩ := h
  obtain ⟨p1,p2⟩ := unchanged U hu x
  rw [← p2]
  exact box _ ((norm_preserved U hu x).trans unit) (p1.trans p) a b c d e pr

theorem outside (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (big : 91 ≤ 972*P₂ x) (U : Matrix10) (hu : Unitary16.Unitary U)
    (h : InBox (move U x)) : mass (move U x) 2 < K (move U x) := by
  by_contra! hle
  linarith only [one_cut x unit p ⟨U,hu,h,hle⟩,big]

end Cut16
