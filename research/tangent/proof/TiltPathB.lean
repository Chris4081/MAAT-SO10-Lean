import TiltEdges

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

set_option maxHeartbeats 26000000
def diffB (_a b c : ℝ) : PairBox.PairAmp := ![0,b,-b,0,b,-b,0,0,c,-c]

theorem changeB (a b c : ℝ) :
    changeAmp (ampB a b c) 4 6 = diffB a b c := by
  funext l
  fin_cases l <;> simp +decide [changeAmp,ampB,diffB]

theorem tiltBPath (a b c : ℝ) :
    TiltPath (fieldB a b c) (tiltDir (ampB a b c) 4 6)
    (2*(2*b^2+c^2)) (16*(a^2*b^2+9*b^4+8*b^2*c^2+3*c^4)) (8*c*(a^2*c+2*a*b^2-12*b^2*c)) := by
  rw [lift_edge,changeB]
  unfold fieldB
  constructor
  · rw [(ns_chart _).1]
    simp [diffB,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampB,diffB,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2]
    simp [PairBox.degree,ampB,diffB,Fin.sum_univ_succ]
    ring
  intro r
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart]
  simp [PairBox.W,PairBox.haf,ampB,diffB,Fin.sum_univ_succ]
  ring

end PairProbe
#check PairProbe.changeB
#print axioms PairProbe.changeB
#check PairProbe.tiltBPath
#print axioms PairProbe.tiltBPath
