import TiltEdges

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

set_option maxHeartbeats 26000000
def diffC (_a b _c : ℝ) : PairBox.PairAmp := ![0,b,b,b,-b,-b,-b,0,0,0]

theorem changeC (a b c : ℝ) :
    changeAmp (ampB a b c) 0 2 = diffC a b c := by
  funext l
  fin_cases l <;> simp +decide [changeAmp,ampB,diffC]

theorem tiltCPath (a b c : ℝ) :
    TiltPath (fieldB a b c) (tiltDir (ampB a b c) 0 2)
    (6*b^2) (24*b^2*(a^2+11*b^2+2*c^2)) (-24*b^2*(2*a*c+4*b^2-3*c^2)) := by
  rw [lift_edge,changeC]
  unfold fieldB
  constructor
  · rw [(ns_chart _).1]
    simp [diffC,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampB,diffC,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2]
    simp [PairBox.degree,ampB,diffC,Fin.sum_univ_succ]
    ring
  intro r
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart]
  simp [PairBox.W,PairBox.haf,ampB,diffC,Fin.sum_univ_succ]
  ring

end PairProbe
#check PairProbe.changeC
#print axioms PairProbe.changeC
#check PairProbe.tiltCPath
#print axioms PairProbe.tiltCPath
