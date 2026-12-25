import TiltEdges

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

set_option maxHeartbeats 26000000
def diffA (a b : ℝ) : PairBox.PairAmp := ![a,-a,0,0,0,b,b,-b,-b,0]

theorem changeA (a b : ℝ) :
    changeAmp (ampA a b) 2 4 = diffA a b := by
  funext l
  fin_cases l <;> simp +decide [changeAmp,ampA,diffA]

theorem tiltAPath (a b : ℝ) :
    TiltPath (fieldA a b) (tiltDir (ampA a b) 2 4)
    (2*(a^2+2*b^2)) (8*(7*a^4+15*a^2*b^2+20*b^4)) (-24*b^2*(a^2+2*b^2)) := by
  rw [lift_edge,changeA]
  unfold fieldA
  constructor
  · rw [(ns_chart _).1]
    simp [diffA,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampA,diffA,Fin.sum_univ_succ]
    ring
  · intro r
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2]
    simp [PairBox.degree,ampA,diffA,Fin.sum_univ_succ]
    ring
  intro r
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart]
  simp [PairBox.W,PairBox.haf,ampA,diffA,Fin.sum_univ_succ]
  ring

end PairProbe
#check PairProbe.changeA
#print axioms PairProbe.changeA
#check PairProbe.tiltAPath
#print axioms PairProbe.tiltAPath
