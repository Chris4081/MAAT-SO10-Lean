import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace DoubleStep
set_option maxHeartbeats 5500000

-- N is the squared norm. W is the squared norm of the exterior square.
def Base (N W t : ℝ) : Prop :=
  ∃ R : ℝ, R ≤ (N-t)^2 ∧ W-R ≤ 6*t*(N-t)

theorem base (N W t : ℝ) (h : Base N W t) :
    W ≤ N^2+4*N*t-5*t^2 := by
  obtain ⟨R,a,b⟩ := h
  linarith

-- t = last occupation, u = third smallest. The scaled minimum is
-- 1.6*q - 0.6*x, with q adjusted down from a Rayleigh quotient if needed.
def Triple (N W u : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ N/2 ∧ W ≤ 9/5*N^2 ∧
  ∃ t q x R : ℝ, 0 ≤ t ∧ t ≤ u ∧ q ≤ u ∧ R ≤ 4*x*(N-t-x) ∧
    Base (N+0.6*t) (1.6*W-0.6*R) (1.6*q-0.6*x)

theorem third (N W u : ℝ) (h : Triple N W u) :
    W ≤ 5/8*N^2+19/4*N*u-5797/1400*u^2 := by
  obtain ⟨hu,un,cap,t,q,x,R,ht,tu,qu,rr,one⟩ := h
  by_cases small : u ≤ 2/5*N
  · have step := base _ _ _ one
    have qpos := mul_nonneg (sub_nonneg.mpr qu)
      (show 0 ≤ 4*N-32/7*(u+q)-12/35*t by linarith)
    have tpos := mul_nonneg (sub_nonneg.mpr tu)
      (show 0 ≤ 1083/1400*(u+t)-12/35*u+3/4*N by linarith)
    linarith only [step,rr,qpos,tpos,sq_nonneg (x-8*q/7+16*t/35)]
  · linarith only [cap,mul_nonneg (show 0 ≤ u-2/5*N by linarith)
       (show 0 ≤ N/2-u by linarith),mul_nonneg (show 0 ≤ N by linarith)
       (show 0 ≤ u-2/5*N by linarith),sq_nonneg N]

def Tail3 (W j u : ℝ) : Prop :=
  ∃ q x R : ℝ, q ≤ u ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+2.2*j) (3.2*W-2.2*R) (3.2*q-2.2*x)

def Tail5 (W j u : ℝ) : Prop :=
  ∃ q x R : ℝ, q ≤ u ∧ R ≤ 4*x*(1-j-x) ∧
    Triple (1+1.4*j) (2.4*W-1.4*R) (2.4*q-1.4*x)

theorem tail3 (W j u : ℝ) (hi : 32/25 ≤ W) (hj : 0 ≤ j) (ord : j ≤ u)
    (h : Tail3 W j u) : 0.397 < u+1.1*j := by
  obtain ⟨q,x,R,qu,rr,b⟩ := h
  have g := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 0.397-1.1*j-q := by linarith
  have w : j ≤ 397/2100 := by linarith
  linarith only [hi,rr,g,z,mul_nonneg hj z,sq_nonneg (0.397-1.1*j-q),
    sq_nonneg (x-16*q/15+32*j/75),w,sq_nonneg (397/2100-j)]

theorem tail5 (W j u : ℝ) (hi : 32/25 ≤ W) (hj : 0 ≤ j) (ord : j ≤ u)
    (h : Tail5 W j u) : 0.3358 < u+0.65*j := by
  obtain ⟨q,x,R,qu,rr,b⟩ := h
  have g := third _ _ _ b
  by_contra! h
  have z : 0 ≤ 0.3358-0.65*j-q := by linarith
  have w : j ≤ 1679/8250 := by linarith
  linarith only [hi,rr,g,z,mul_nonneg hj z,sq_nonneg (0.3358-0.65*j-q),
    sq_nonneg (x-69564*q/68579+5325*j/9797+375/9797),w,
    mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ 1679/8250+j by linarith)]

#print axioms base
#print axioms third
#print axioms tail3
#print axioms tail5
end DoubleStep
