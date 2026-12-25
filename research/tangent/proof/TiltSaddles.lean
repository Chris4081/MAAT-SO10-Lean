import TiltPathA
import TiltPathB
import TiltPathC
import ExampleA
import CloudRoot

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

set_option maxHeartbeats 16000000

theorem tilt81 (a b : ℝ) (n : N (fieldA a b) = 1) (p : P₁ (fieldA a b) = 7/54) :
    let x := fieldA a b
    let u := tiltDir (ampA a b) 2 4
    emb u ∈ tangent x ∧ Kform x (-9) u u = -256/27 := by
  intro x u
  obtain ⟨ta,f⟩ := path_cost x u _ _ _ (tiltAPath a b) n p (-9)
  obtain ⟨e,g,h⟩ := polynomialsA a b
  have v : S (fieldA a b) = 56/27 := by rw [S_purity,p];norm_num
  have l : (4*a^2+6*b^2)^2=1 := by rw [←e,n];norm_num
  refine ⟨ta,?_⟩
  have j : Audit.J (-9) x = 45*(4*a^2+6*b^2) := by
    rw [Audit.J,show W x = _ from h,show S x = _ from g]
    linarith only [l,e,n]
  rw [f,j]
  linarith only [v,g,l]

theorem tiltB_negative (a b c k : ℝ) (g : a^2+3*b^2 = 2/15) (h : b^2+c^2 = 13/45)
    (small : b^2 ≤ 1/200) (phase : a*c ≤ 0) (price : k ≤ 2) :
    let x := fieldB a b c
    let u := tiltDir (ampB a b c) 4 6
    emb u ∈ tangent x ∧ Kform x k u u < 0 := by
  intro x u
  obtain ⟨n,p,_⟩ := real_B a b c k g h small phase price
  obtain ⟨ta,f⟩ := path_cost x u _ _ _ (tiltBPath a b c) n p k
  have s : S x = 56/27 := by rw [S_purity,show P₁ x = _ from p];norm_num
  have val : Kform x k u u = 432*(b^2)^3+
      (16*k+1728*(a*c)-3912/5)*(b^2)^2+
      (1776/5*(a*c)+416*k/135+30152/75)*b^2+9776*k/6075-42016/3375 := by
    rw [f,Audit.J,s,show W x = _ from (polynomialsB a b c).2.2,show c^4=(c^2)^2 by ring,
      show a^2 = 2/15-3*b^2 by linarith,show c^2 = 13/45-b^2 by linarith]
    ring_nf
    rw [show c^2 = 13/45-b^2 by linarith]
    ring
  have u1 : 16*k+1728*(a*c)-3912/5 ≤ 0 := by linarith
  have u2 : 1776/5*(a*c)+416*k/135+30152/75 ≤ 410 := by linarith
  refine ⟨ta,?_⟩
  rw [val]
  linarith only [mul_nonpos_of_nonpos_of_nonneg u1 (sq_nonneg (b^2)),price,
    mul_le_mul u2 small (sq_nonneg b) (by norm_num),pow_le_pow_left₀ (sq_nonneg b) small 3]

theorem tiltC_negative (a b c k : ℝ) (g : a^2+3*b^2 = 2/3) (h : b^2+c^2 = 1/9)
    (lo : 0.075 ≤ b^2) (hi : b^2 ≤ 0.077) (phase : a*c ≤ -0.12) (price : k ≤ 6) :
    let x := fieldB a b c
    let u := tiltDir (ampB a b c) 0 2
    N x = 1 ∧ P₁ x = 7/54 ∧ emb u ∈ tangent x ∧ Kform x k u u < 0 := by
  intro x u
  obtain ⟨e,g',w⟩ := polynomialsB a b c
  have n : N x = 1 := by rw [show N x = _ from e];linarith only [g,h]
  have s : S x = 56/27 := by rw [show S x = _ from g',g,h];norm_num
  have p : P₁ x = 7/54 := by rw [S_purity] at s;linarith
  obtain ⟨ta,f⟩ := path_cost x u _ _ _ (tiltCPath a b c) n p k
  have val : Kform x k u u = b^2*(1296*(b^2)^2 +
      (144*b^2-32/9)*k + (5184*b^2+432)*(a*c) -216*b^2+56) := by
    rw [f,Audit.J,s,show W x = _ from w,show a^2 = 2/3-3*b^2 by linarith,
      show c^2 = 1/9-b^2 by linarith]
    ring
  refine ⟨n,p,ta,?_⟩
  rw [val]
  apply mul_neg_of_pos_of_neg (by linarith only [lo])
  linarith only [mul_le_mul_of_nonneg_left price (show 0 ≤ 144*b^2-32/9 by linarith),
    mul_le_mul_of_nonneg_left phase (show 0 ≤ 5184*b^2+432 by positivity),
    pow_le_pow_left₀ (sq_nonneg b) hi 2,lo,hi]

end PairProbe
#check PairProbe.tilt81
#print axioms PairProbe.tilt81
#check PairProbe.tiltB_negative
#print axioms PairProbe.tiltB_negative
#check PairProbe.tiltC_negative
#print axioms PairProbe.tiltC_negative
