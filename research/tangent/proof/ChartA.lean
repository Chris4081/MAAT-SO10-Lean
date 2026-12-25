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
def ampA (a b : ℝ) : PairAmp := ![a,a,a,a,b,b,b,b,b,b]
def deltaA : PairAmp := ![1,-1,0,0,0,0,0,0,0,0]
def fieldA (a b : ℝ) := lift (ampA a b)

theorem polynomialsA (a b : ℝ) :
    N (fieldA a b) = 4*a^2 + 6*b^2 ∧
    S (fieldA a b) = 8*(5*a^4+6*a^2*b^2+9*b^4) ∧
    W (fieldA a b) = 36*(4*a^2*b^2+b^4) := by
  unfold fieldA
  rw [(ns_chart _).1,(ns_chart _).2,wedge_chart]
  simp [PairBox.W,PairBox.degree,PairBox.haf,ampA,Fin.sum_univ_succ]
  constructor <;> first | ring1 | constructor <;> ring

theorem curveA (a b : ℝ) :
    EvenJet (fieldA a b) (lift deltaA) (56*a^2+24*b^2) (8*b^2) := by
  unfold fieldA
  constructor
  · intro t
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampA,deltaA,Fin.sum_univ_succ]
    ring
  · intro t
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2]
    simp [PairBox.degree,ampA,deltaA,Fin.sum_univ_succ]
    ring
  intro t
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart]
  simp [PairBox.W,PairBox.haf,ampA,deltaA,Fin.sum_univ_succ]
  ring

end PairProbe
#check PairProbe.polynomialsA
#print axioms PairProbe.polynomialsA
#check PairProbe.curveA
#print axioms PairProbe.curveA
