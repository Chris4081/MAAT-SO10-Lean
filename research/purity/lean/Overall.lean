import Transfer
import Hodge
noncomputable section
namespace VZero
set_option maxHeartbeats 6000000

-- q1,...,q10 are natural occupations. B,F,C are sector masses.
-- v=0 is used in the block identities and in Split.
theorem combined (W q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 B F C m y M V R p : ℝ)
    (ord : q2 ≤ q1 ∧ q3 ≤ q2 ∧ q4 ≤ q3 ∧ q5 ≤ q4 ∧ q6 ≤ q5 ∧ q7 ≤ q6 ∧ q8 ≤ q7 ∧ q9 ≤ q8 ∧ q10 ≤ q9)
    (tr : q1+q2+q3+q4+q5+q6+q7+q8+q9+q10=4)
    (s2 : q1^2+q2^2+q3^2+q4^2+q5^2+q6^2+q7^2+q8^2+q9^2+q10^2=56/27)
    (cap : q1 ≤ 1) (low : 0 ≤ q10) (axis : Axis W q1)
    (geo : ∃ J x z l : ℝ, W-J ≤ 6*q10*(1-q10) ∧ J ≤ (1-q10)^2 ∧ Eighth W q10 q8 J ∧
       q1-q10 ≤ x ∧ x+z=1-q10 ∧ 0 ≤ l ∧ J ≤ 4*x*(z-l)+4*l*(z-l))
    (W0 : W=m^2+y^2) (M0 : M=(6-(q1+q2+q3+q4))^2-12*m^2)
    (V0 : V=q5^2+q6^2+q7^2+q8^2+q9^2+q10^2-(4-(q1+q2+q3+q4))^2/6)
    (R0 : R=(1-q1)^2+(1-q2)^2+(1-q3)^2+(1-q4)^2-2*y^2)
    (split : Split W (8/3-(q1+q2+q3+q4)) B F C)
    (case0 : B+F=0 ∨ 8/3-(q1+q2+q3+q4) ≤ 1/50)
    (scale : 972*p=58+27*W) :
    16*(8/3-(q1+q2+q3+q4)) ≤ M+6*V+6*R ∧ p ≤ 89/972 := by
  apply defect_zero W _ B F C M V R p split _ (by rcases case0 with h|h; exact .inl h; right; linarith) _ scale
  · intro hw
    obtain ⟨J,x,z,l,t,u,v,w,k,m0,n⟩ := geo
    obtain ⟨a,h1,h2⟩ := link q1 q10 x z l J w k m0 n u
    have e := level W _ _ _ _ _ _ _ _ _ _ ord tr s2 cap hw axis low ⟨J,a,t,u,v,h1,h2⟩
    linarith only [e]
  · have e := SharedR.defect W (q1+q2+q3+q4) ((1-q1)^2+(1-q2)^2+(1-q3)^2+(1-q4)^2)
      m 0 y V M R (by linarith only [s2,V0]) (by linarith only [W0]) M0 (by linarith only [R0])
    linarith only [e]
#print axioms combined
end VZero
