import TiltEdges

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
open PairLift (lift)
open PairBox (PairAmp)
set_option maxHeartbeats 26000000
set_option maxRecDepth 4500

def ampD (a b c d e f : ℝ) : PairAmp := ![a,0,b,0,c,0,d,e,0,f]
def jumpD : PairAmp := ![0,1,0,1,0,-1,0,0,-1,0]
def boostD (a b c d e f : ℝ) :=
  (c+e)*(d+f) + (-(a+b))*((c+e)+(d+f))

theorem hidden_path (a b c d e f : ℝ) :
    let x := lift (ampD a b c d e f)
    TiltPath x (lift jumpD) 4 (12*N x) (4*N x + 8*boostD a b c d e f) := by
  intro x
  unfold x
  constructor
  · rw [(ns_chart _).1]
    norm_num [jumpD,Fin.sum_univ_succ]
  · intro t
    rw [lift_line,(ns_chart _).1,(ns_chart _).1]
    simp [ampD,jumpD,Fin.sum_univ_succ]
    ring
  · intro t
    rw [lift_line,(ns_chart _).2,(ns_chart _).2,(ns_chart _).2,(ns_chart _).1]
    simp [PairBox.degree,ampD,jumpD,Fin.sum_univ_succ]
    ring
  intro t
  rw [lift_line,wedge_chart,wedge_chart,wedge_chart,(ns_chart _).1]
  simp [PairBox.W,PairBox.haf,ampD,jumpD,Fin.sum_univ_succ,boostD]
  ring

/-- Geometric detection on a whole region. No stationarity is inferred here. -/
theorem hidden_direction (a b c d e f k : ℝ)
    (u : 0.788355 ≤ c+e) (v : 0.136432 ≤ d+f) (w : 0.950159 ≤ -(a+b))
    (ku : k ≤ 4.1068) (n : N (lift (ampD a b c d e f)) = 1)
    (p : P₁ (lift (ampD a b c d e f)) = 7/54)
    (j : Audit.J k (lift (ampD a b c d e f)) ≤ 18.786403) :
    let x := lift (ampD a b c d e f)
    emb (lift jumpD) ∈ tangent x ∧ Kform x k (lift jumpD) (lift jumpD) < -15.43 ∧
      ¬ (combined x k standard).PosSemidef := by
  intro x
  have b1 := mul_le_mul u v (by norm_num) (by linarith only [u])
  have b2 := mul_le_mul w (add_le_add u v) (by norm_num) (by linarith only [w])
  have g : 0.98625 ≤ boostD a b c d e f := by
    unfold boostD
    linarith only [b1,b2]
  obtain ⟨ta,fm⟩ := path_cost x (lift jumpD) _ _ _ (hidden_path a b c d e f) n p k
  have r : Kform x k (lift jumpD) (lift jumpD) < -15.43 := by
    rw [fm,n]
    change Audit.J k x ≤ _ at j
    linarith only [ku,g,j]
  refine ⟨ta,r,detects x (lift jumpD) k standard (in_standard jumpD) ta ?_⟩
  rw [k_diag] at r
  linarith only [r]

end PairProbe
#check PairProbe.hidden_path
#print axioms PairProbe.hidden_path
#check PairProbe.hidden_direction
#print axioms PairProbe.hidden_direction
