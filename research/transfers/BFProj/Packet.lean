import BFProj.Joint
import PairAxis.Projection

/-! Common witnesses from the actual complex state, including vanishing
block masses and a zero top target. -/
noncomputable section
namespace BFProj
open Fock16 Purity16

theorem packet (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    Blocks (FourCut.M x) (FourCut.Vout x) (FourCut.occupation x) :=
  packet_of_projection x hx unit (PairAxis.projection x hx)

#print axioms packet
end BFProj
