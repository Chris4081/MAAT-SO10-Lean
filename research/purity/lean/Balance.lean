import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace SharedR
set_option maxHeartbeats 6000000

-- Rotations here have real entries, so the very same rows act in a complex eigenbasis.
theorem rotation (a b c : ℝ) (ab : b ≤ a) (bc : c ≤ b) :
    ∃ x y r : ℝ, x^2+y^2=1 ∧ a*x^2+c*y^2=(a+b+c)/3 ∧ r^2=1/2 := by
  have hr : (Real.sqrt (1/2))^2 = 1/2 := Real.sq_sqrt (by linarith)
  by_cases h : a=c
  · exact ⟨1,0,_,by norm_num,by linarith,hr⟩
  have ha : 0 < a-c := sub_pos.mpr (lt_of_le_of_ne (bc.trans ab) (Ne.symm h))
  let t := (a+b-2*c)/(3*(a-c))
  have ok : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have cut : t ≤ 1 := (div_le_iff₀ (by linarith : 0 < 3*(a-c))).mpr (by linarith)
  have eq : t*(3*(a-c))=a+b-2*c := div_mul_cancel₀ _ (by linarith)
  refine ⟨Real.sqrt t,Real.sqrt (1-t),_,?_,?_,hr⟩
  · rw [Real.sq_sqrt ok, Real.sq_sqrt (sub_nonneg.mpr cut)]
    ring
  · rw [Real.sq_sqrt ok, Real.sq_sqrt (sub_nonneg.mpr cut)]
    linarith only [eq]

def gram3 (q00 q01 q02 q11 q12 q22 u v w : ℝ) : ℝ :=
  q00*u*u + q01*u*v + q02*u*w + q11*v*v + q12*v*w + q22*w*w

-- P is the trace of the real quadratic form of the squared deletion norms.
def Delete3 (a b c P : ℝ) : Prop :=
  ∃ q00 q01 q02 q11 q12 q22 : ℝ, P=q00+q11+q22 ∧
  ∀ u v w : ℝ, (u)*(u)+(v)*(v)+(w)*(w)=1 →
    gram3 q00 q01 q02 q11 q12 q22 u v w ≤ (1-(a*(u)^2+b*(v)^2+c*(w)^2))^2

theorem balanced3 (a b c P : ℝ) (ab : b ≤ a) (bc : c ≤ b) (h : Delete3 a b c P) :
    P ≤ (3-(a+b+c))^2/3 := by
  obtain ⟨q00,q01,q02,q11,q12,q22,tr,del⟩ := h
  obtain ⟨x,y,r,xy,ac,hr⟩ := rotation a b c ab bc
  have ru := congrArg (fun u : ℝ => r^2*u) xy
  have rv := congrArg (fun u : ℝ => r^2*u) ac
  dsimp only at ru rv
  have N0 : (x)*(x)+(0)*(0)+(y)*(y)=1 := by linarith only [xy,ru,hr]
  have V0 : a*(x)^2+b*(0)^2+c*(y)^2=(a+b+c)/3 := by linarith only [ac,rv,congrArg (fun u : ℝ => (a+c)*u) ru,congrArg (fun u : ℝ => a*u) hr,congrArg (fun u : ℝ => b*u) hr,congrArg (fun u : ℝ => c*u) hr]
  have E0 := del (x) (0) (y) N0
  rw [V0] at E0
  have _orth10 : (-r*y)*(x)+(r)*(0)+(r*x)*(y)=0 := by linarith only [ru,hr]
  have N1 : (-r*y)*(-r*y)+(r)*(r)+(r*x)*(r*x)=1 := by linarith only [xy,ru,hr]
  have V1 : a*(-r*y)^2+b*(r)^2+c*(r*x)^2=(a+b+c)/3 := by linarith only [ac,rv,congrArg (fun u : ℝ => (a+c)*u) ru,congrArg (fun u : ℝ => a*u) hr,congrArg (fun u : ℝ => b*u) hr,congrArg (fun u : ℝ => c*u) hr]
  have E1 := del (-r*y) (r) (r*x) N1
  rw [V1] at E1
  have _orth20 : (-r*y)*(x)+(-r)*(0)+(r*x)*(y)=0 := by linarith only [ru,hr]
  have _orth21 : (-r*y)*(-r*y)+(-r)*(r)+(r*x)*(r*x)=0 := by linarith only [ru,hr]
  have N2 : (-r*y)*(-r*y)+(-r)*(-r)+(r*x)*(r*x)=1 := by linarith only [xy,ru,hr]
  have V2 : a*(-r*y)^2+b*(-r)^2+c*(r*x)^2=(a+b+c)/3 := by linarith only [ac,rv,congrArg (fun u : ℝ => (a+c)*u) ru,congrArg (fun u : ℝ => a*u) hr,congrArg (fun u : ℝ => b*u) hr,congrArg (fun u : ℝ => c*u) hr]
  have E2 := del (-r*y) (-r) (r*x) N2
  rw [V2] at E2
  have same : gram3 q00 q01 q02 q11 q12 q22 (x) (0) (y) + gram3 q00 q01 q02 q11 q12 q22 (-r*y) (r) (r*x) + gram3 q00 q01 q02 q11 q12 q22 (-r*y) (-r) (r*x) = P := by
    unfold gram3
    rw [tr]
    have fact := sub_eq_zero.mpr hr
    have fact2 := sub_eq_zero.mpr xy
    linarith only [mul_eq_zero_of_right (q00+q22) fact2,mul_eq_zero_of_right (q00*y^2+q11+q22*x^2-q02*x*y) fact]
  linarith only [same,E0,E1,E2]

def gram4 (q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 u v w t : ℝ) : ℝ :=
  q00*u*u + q01*u*v + q02*u*w + q03*u*t + q11*v*v + q12*v*w + q13*v*t + q22*w*w + q23*w*t + q33*t*t

-- P is the trace of the real quadratic form of the squared deletion norms.
def Delete4 (a b c d P : ℝ) : Prop :=
  ∃ q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 : ℝ, P=q00+q11+q22+q33 ∧
  ∀ u v w t : ℝ, (u)*(u)+(v)*(v)+(w)*(w)+(t)*(t)=1 →
    gram4 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 u v w t ≤ (1-(a*(u)^2+b*(v)^2+c*(w)^2+d*(t)^2))^2

theorem balanced4 (a b c d P : ℝ) (h : Delete4 a b c d P) :
    P ≤ (4-(a+b+c+d))^2/4 := by
  obtain ⟨q00,q01,q02,q03,q11,q12,q13,q22,q23,q33,tr,del⟩ := h
  have N0 : (1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)=1 := by ring
  have V0 : a*(1/2 : ℝ)^2+b*(1/2 : ℝ)^2+c*(1/2 : ℝ)^2+d*(1/2 : ℝ)^2=(a+b+c+d)/4 := by ring
  have E0 := del (1/2 : ℝ) (1/2 : ℝ) (1/2 : ℝ) (1/2 : ℝ) N0
  rw [V0] at E0
  have _orth10 : (1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)=0 := by ring
  have N1 : (1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)=1 := by ring
  have V1 : a*(1/2 : ℝ)^2+b*(1/2 : ℝ)^2+c*(-1/2 : ℝ)^2+d*(-1/2 : ℝ)^2=(a+b+c+d)/4 := by ring
  have E1 := del (1/2 : ℝ) (1/2 : ℝ) (-1/2 : ℝ) (-1/2 : ℝ) N1
  rw [V1] at E1
  have _orth20 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)=0 := by ring
  have _orth21 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(-1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)=0 := by ring
  have N2 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)=1 := by ring
  have V2 : a*(1/2 : ℝ)^2+b*(-1/2 : ℝ)^2+c*(1/2 : ℝ)^2+d*(-1/2 : ℝ)^2=(a+b+c+d)/4 := by ring
  have E2 := del (1/2 : ℝ) (-1/2 : ℝ) (1/2 : ℝ) (-1/2 : ℝ) N2
  rw [V2] at E2
  have _orth30 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)=0 := by ring
  have _orth31 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(1/2 : ℝ)*(-1/2 : ℝ)=0 := by ring
  have _orth32 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(-1/2 : ℝ)*(1/2 : ℝ)+(1/2 : ℝ)*(-1/2 : ℝ)=0 := by ring
  have N3 : (1/2 : ℝ)*(1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(-1/2 : ℝ)*(-1/2 : ℝ)+(1/2 : ℝ)*(1/2 : ℝ)=1 := by ring
  have V3 : a*(1/2 : ℝ)^2+b*(-1/2 : ℝ)^2+c*(-1/2 : ℝ)^2+d*(1/2 : ℝ)^2=(a+b+c+d)/4 := by ring
  have E3 := del (1/2 : ℝ) (-1/2 : ℝ) (-1/2 : ℝ) (1/2 : ℝ) N3
  rw [V3] at E3
  have same : gram4 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 (1/2 : ℝ) (1/2 : ℝ) (1/2 : ℝ) (1/2 : ℝ) + gram4 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 (1/2 : ℝ) (1/2 : ℝ) (-1/2 : ℝ) (-1/2 : ℝ) + gram4 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 (1/2 : ℝ) (-1/2 : ℝ) (1/2 : ℝ) (-1/2 : ℝ) + gram4 q00 q01 q02 q03 q11 q12 q13 q22 q23 q33 (1/2 : ℝ) (-1/2 : ℝ) (-1/2 : ℝ) (1/2 : ℝ) = P := by
    unfold gram4
    rw [tr]
    ring
  linarith only [same,E0,E1,E2,E3]


theorem remainder (P U R v y L : ℝ) (h : P ≤ (4-L)^2/4)
    (count : P=v^2+2*y^2) (defR : R=U+(4-L)^2/4-v^2-2*y^2) :
    U ≤ R := by linarith

-- The two-dimensional compression contains a leading singular direction and the first axis.
theorem singular_plane (a c Y q₁ q₂ s t : ℝ) (s1 : Y ≤ q₁+q₂)
    (d1 : q₁ ≤ (1-s)^2) (d2 : q₂ ≤ (1-t)^2) (eq : s=t) (order : a+c ≤ s+t)
    (hs : s ≤ 1) : Y ≤ (2-a-c)^2/2 ∧ Y ≤ (1-a)^2+(1-c)^2 := by
  have cmp := pow_le_pow_left₀ (show 0 ≤ 2-2*s by linarith)
    (show 2-2*s ≤ 2-a-c by linarith) 2
  rw [← eq] at d2
  constructor <;> linarith only [s1,d1,d2,cmp,sq_nonneg (a-c)]
#print axioms rotation
#print axioms balanced3
#print axioms balanced4
#print axioms remainder
#print axioms singular_plane
end SharedR
