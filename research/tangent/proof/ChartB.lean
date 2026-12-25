import PairChart
import PairJet

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open PairLift (lift)
open PairBox (PairAmp)
set_option maxHeartbeats 18000000
def ampB (a b c : ℝ) : PairAmp := ![a,b,b,b,b,b,b,c,c,c]
def deltaB : PairAmp := ![0,0,0,0,0,0,0,1,-1,0]
def fieldB (a b c : ℝ) := lift (ampB a b c)

theorem polynomialsB (a b c : ℝ) :
    N (fieldB a b c) = a^2+6*b^2+3*c^2 ∧
    S (fieldB a b c) = 4*(a^2+3*b^2)^2+24*(b^2+c^2)^2 ∧
    W (fieldB a b c) = 12*a^2*c^2+48*a*b^2*c+48*b^4+72*b^2*c^2 := by
  unfold fieldB
  rw [(ns_chart _).1,(ns_chart _).2,wedge_chart]
  simp [PairBox.W,PairBox.degree,PairBox.haf,ampB,Fin.sum_univ_succ]
  constructor <;> first | ring1 | constructor <;> ring

theorem curveB (a b c : ℝ) :
    EvenJet (fieldB a b c) (lift deltaB) (32*b^2+48*c^2) (8*a^2) := by
  unfold fieldB
  constructor
  · intro t
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampB,deltaB,Fin.sum_univ_succ]
    ring
  · intro t
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2]
    simp [PairBox.degree,ampB,deltaB,Fin.sum_univ_succ]
    ring
  intro t
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart]
  simp [PairBox.W,PairBox.haf,ampB,deltaB,Fin.sum_univ_succ]
  ring

end PairProbe
#check PairProbe.polynomialsB
#print axioms PairProbe.polynomialsB
#check PairProbe.curveB
#print axioms PairProbe.curveB
