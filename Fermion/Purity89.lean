import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Purity89
set_option maxHeartbeats 3000000

-- a,b,c = squared masses of the 4,2,0 sectors. f = Re ⟨A∧C,B∧B⟩.
theorem cut (a b c W f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : a+b+c=1) (occupation : 4*a+2*b=8/3)
    (cross : 3*f^2 ≤ 4*a*c*b^2)
    (w : W ≤ 4*a*c+4*f+4/3*b^2+4*b*c) :
    W ≤ 31/27 ∧ (W = 31/27 → b=1/3) := by
  have aa : a=2/3-b/2 := by linarith
  have cc : c=1/3-b/2 := by linarith
  have hh : b ≤ 2/3 := by linarith
  let L := (7-3*b)*(1+3*b)/27
  have lp : 0 < L := by
    unfold L
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have kp : 0 < 49+546*b-423*b^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_left hh hb]
  have ident : L^2-64/3*a*c*b^2 =
      (3*b-1)^2*(49+546*b-423*b^2)/729 := by
    unfold L
    rw [aa,cc]
    ring
  have up : 4*f ≤ L := by
    by_contra ht
    have q := mul_pos (sub_pos.mpr (lt_of_not_ge ht)) (show 0 < 4*f+L by linarith)
    linarith only [q,ident,cross,mul_nonneg (sq_nonneg (3*b-1)) kp.le]
  have eq : 31/27-(4*a*c+4/3*b^2+4*b*c)=L := by
    unfold L
    rw [aa,cc]
    ring
  constructor
  · linarith
  · intro h
    have same : 4*f=L := by linarith
    by_contra hn
    have hp := mul_pos (sq_pos_of_ne_zero (show 3*b-1 ≠ 0 by intro h'; apply hn; linarith)) kp
    rw [← same] at ident
    linarith only [ident,cross,hp]

theorem purity (W p1 p2 : ℝ) (p : p1=7/54)
    (w : W=2-32*p1+36*p2) :
    (p2 ≤ 89/972 ↔ W ≤ 31/27) ∧ (p2 = 89/972 ↔ W = 31/27) := by
  constructor <;> constructor <;> intro <;> linarith

-- equality in the occupation Cauchy bound forces the traceless residual to vanish
theorem variance (s t err : ℝ) (v : s = t^2/4+(4-t)^2/6+err)
    (target : s=56/27) (nonneg : 0 ≤ err) (ht : 8/3 ≤ t) :
    t=8/3 ∧ err=0 := by
  have h : t=8/3 := by nlinarith [sq_nonneg (t-8/3)]
  rw [h] at v
  constructor <;> linarith

theorem witness :
    (4*(12:ℝ)^2+6*4^2)/(16*18^2)=7/54 ∧
    (372/(18:ℝ)^2-2+32*(7/54))/36=89/972 := by
  norm_num

#print axioms cut
#print axioms purity
#print axioms variance
#print axioms witness
end Purity89
