import SymCheck.LocalData
noncomputable section
namespace PairBox
set_option maxHeartbeats 6000000
abbrev Triad := ℝ × ℝ × ℝ
def dot3 (p q : Triad) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2
def mass3 (p : Triad) := p.1^2+p.2.1^2+p.2.2^2
def cross3 (p q : Triad) : Triad :=
  (p.2.1*q.2.2+p.2.2*q.2.1,p.1*q.2.2+p.2.2*q.1,p.1*q.2.1+p.2.1*q.1)
lemma cs3 (p q : Triad) : dot3 p q ^2 ≤ mass3 p * mass3 q := by
  unfold dot3 mass3
  linarith only [sq_nonneg (p.1*q.2.1-p.2.1*q.1),sq_nonneg (p.1*q.2.2-p.2.2*q.1),
    sq_nonneg (p.2.1*q.2.2-p.2.2*q.2.1)]
lemma product3 (p q : Triad) :
    3*mass3 (cross3 p q) ≤ (mass3 p+mass3 q)^2 := by
  have a := cs3 p q
  have b := sq_nonneg (mass3 p-mass3 q)
  unfold dot3 mass3 cross3 at *
  linarith only [a,b,sq_nonneg (p.1*q.1-p.2.1*q.2.1),sq_nonneg (p.1*q.1-p.2.2*q.2.2),
    sq_nonneg (p.2.1*q.2.1-p.2.2*q.2.2)]
lemma mixed3 (p q r : Triad) (a : ℝ) :
    6*a*dot3 r (cross3 p q) ≤ (mass3 p+mass3 q)*(a^2+3*mass3 r) := by
  let c := mass3 p+mass3 q
  have h : 0 ≤ c := by unfold c mass3; positivity
  have e : 0 ≤ mass3 r := by unfold mass3; positivity
  have u : 3*(dot3 r (cross3 p q))^2 ≤ mass3 r*c^2 :=
    by linarith only [cs3 r (cross3 p q),mul_le_mul_of_nonneg_left (product3 p q) e]
  have v : (6*a*dot3 r (cross3 p q))^2 ≤ (c*(a^2+3*mass3 r))^2 := by
    linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg a),sq_nonneg (c*(a^2-3*mass3 r))]
  exact le_of_sq_le_sq v (by change 0 ≤ c*(a^2+3*mass3 r); positivity)
def left3 (x : PairAmp) : Triad := (x 1,x 2,x 3)
def right3 (x : PairAmp) : Triad := (x 4,x 5,x 6)
def tail3 (x : PairAmp) : Triad := (x 9,x 8,x 7)
lemma cap3 (x : PairAmp) :
    let a := x 0
    let e := mass3 (tail3 x)
    let c := mass3 (left3 x)+mass3 (right3 x)
    W x ≤ (a^2+3*e+2*c)^2/3 + 4*c*e := by
  have b := product3 (left3 x) (right3 x)
  have f := mixed3 (left3 x) (right3 x) (tail3 x) (x 0)
  have g := cs3 (left3 x) (tail3 x)
  have h := cs3 (right3 x) (tail3 x)
  have d := sq_nonneg ((x 0)^2-3*mass3 (tail3 x))
  simp [W,Fin.sum_univ_succ,haf,mass3,dot3,cross3,left3,right3,tail3] at *
  linarith only [b,f,g,h,d]
theorem any_pair (x : PairAmp) (L : ℝ) (adm : admissible x L) :
    W x ≤ (6-L)^2/12 + 2*(1-L/4)^2 := by
  let c := mass3 (left3 x)+mass3 (right3 x)
  let e := mass3 (tail3 x)
  obtain ⟨n,_,h⟩ := adm
  have nn : (x 0)^2+c+e=1 := by
    simp [Fin.sum_univ_succ] at n
    unfold c e
    simp [mass3,left3,right3,tail3]
    linarith only [n]
  have l : 4*(x 0)^2+2*c=L := by
    simp [degree] at h
    simp [c,mass3,left3,right3]
    linarith only [h]
  have v : (x 0)^2+3*e+2*c=(6-L)/2 := by linarith only [nn,l]
  have z : 1-L/4=e+c/2 := by linarith only [nn,l]
  have p := cap3 x
  change W x ≤ ((x 0)^2+3*e+2*c)^2/3+4*c*e at p
  rw [v] at p
  rw [z]
  linarith only [p,sq_nonneg (e-c/2)]
theorem at_endpoint (x : PairAmp) (adm : admissible x (8/3)) : value x ≤ 89/972 := by
  unfold value
  linarith only [any_pair x _ adm]
end PairBox
#print axioms PairBox.any_pair
#print axioms PairBox.at_endpoint
