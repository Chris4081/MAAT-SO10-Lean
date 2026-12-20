import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Edge
set_option maxHeartbeats 1500000

theorem coarse (M Z G c o : ℝ) (tiny : o ≤ 1/10000000000)
    (m : M ≤ 25/27) (zz : Z ≤ 6*o)
    (gg : G ≤ 4*c*(1/3-c/2)+5*o)
    (goal : 31/27 ≤ M+Z+G) :
    0.3333 ≤ c ∧ c ≤ 0.33336 ∧ 25/27-M ≤ 11*o := by
  have hh : 2*(c-1/3)^2 ≤ 11*o := by linarith
  refine ⟨?_,?_,?_⟩
  · linarith only [hh,tiny,sq_nonneg (c-0.3333)]
  · linarith only [hh,tiny,sq_nonneg (c-0.33336)]
  · linarith [sq_nonneg (c-1/3)]

theorem pairWeights (s x : ℝ) (lo : 1.15470053 ≤ s)
    (nx : 0 ≤ x) (ux : x ≤ 1)
    (prod : (s^3-s)^2 ≤ x*(1-x)^2) :
    0.333 ≤ x ∧ x ≤ 0.334 := by
  have a : 0.38490015 ≤ s^3-s := by
    linarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg s),
      sq_nonneg (s-1.15470053)]
  have l : 0.1481481 ≤ x*(1-x)^2 := by
    linarith only [prod,a,sq_nonneg (s^3-s-0.38490015)]
  have h : x ≤ 0.5 := by
    by_contra hn
    linarith only [l, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn))
      (show 0 ≤ x*(1-x)+x/2-1/4 by linarith [le_of_not_ge hn,mul_nonneg nx (sub_nonneg.mpr ux)])]
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-1/3))
  constructor
  · linarith only [h2,l,sq_nonneg (x-0.333)]
  · linarith only [h2,l,sq_nonneg (x-0.334)]

theorem edge (M Z G u v : ℝ)
    (pos : 0 < u^2+v^2) (tiny : u^2+v^2 ≤ 1/10000000000)
    (m : M ≤ 25/27-5/3*u^2-25/9*v^2+3.145*u*v+3*(u^2+v^2)^2)
    (z : Z ≤ (0.473*u+0.817*v)^2)
    (g : G ≤ 2/9-0.3333*(u^2+3*v^2)+0.944*v^2+v^4) :
    M+Z+G < 31/27 := by
  have small := mul_nonneg (sub_nonneg.mpr tiny) pos.le
  have t : v^4 ≤ (u^2+v^2)^2 := by
    linarith only [sq_nonneg (u^2),sq_nonneg (u*v)]
  have cross : 3.917882*u*v ≤ 1.776*u^2+2.166*v^2 := by
    linarith only [sq_nonneg (3.552*u-3.917882*v),sq_nonneg v]
  linarith only [m,z,g,small,t,cross,pos,sq_nonneg u,sq_nonneg v]
#print axioms coarse
#print axioms pairWeights
#print axioms edge
end Edge
namespace Edge
theorem inner (P U V g h : ℝ) (pp : P ≤ 0.021)
    (uu : U^2=1-P) (vv : V^2=P)
    (gg : g^2 ≤ 1/2) (hh : g^2+h^2 ≤ 3/2) :
    U*g+V*h ≤ 0.85 := by
  linarith only [pp,uu,vv,gg,hh,sq_nonneg (5*U-7*g),sq_nonneg (7*V-h)]

theorem smallRest (P s t : ℝ) (hp : 0 ≤ P)
    (a : s ≤ 1.154700539) (b : t ≤ 0.84)
    (z : 1.15470053 ≤ s*(1-P)+t*P) (p : P ≤ 1) :
    P ≤ 0.00000003 := by
  linarith only [z,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr p),
    mul_nonneg (sub_nonneg.mpr b) hp]
#print axioms inner
#print axioms smallRest
end Edge
namespace Edge
theorem spectral (P s t : ℝ) (ord : t ≤ s)
    (rel : s^2+t^2-s*t=1)
    (rho : 1.143 ≤ s*(1-P)+t*P) :
    P ≤ 0.021 := by
  have half : P ≤ 1/2 := by
    by_contra hn
    have low : 2*1.143 ≤ s+t := by
      linarith only [rho,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (sub_nonneg.mpr ord)]
    linarith only [low,rel,sq_nonneg (s-t),sq_nonneg (s+t-2*1.143)]
  have eq := congrArg (fun x : ℝ => (1-P+P^2)*x) rel
  have qa : 3*1.143^2 ≤ 4*(1-P+P^2) := by
    linarith only [eq,rho,sq_nonneg (P*s+P*t+s-2*t),sq_nonneg (s*(1-P)+t*P-1.143)]
  by_contra hn
  linarith only [qa,le_of_not_ge hn,mul_nonneg (sub_nonneg.mpr half) (sub_nonneg.mpr (le_of_not_ge hn))]
#print axioms spectral
end Edge
