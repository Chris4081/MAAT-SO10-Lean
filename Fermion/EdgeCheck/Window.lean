import EdgeCheck.Rows
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Initial sector and edge estimates. -/
lemma coarseEdge {a b c d e M Z G f l δ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (_hz : 0 ≤ Z) (hg : 0 ≤ G)
    (sum : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ)
    (lo : 0 ≤ δ) (defect : δ ≤ 0.075*(b+d)) (tiny : b+d ≤ 0.0001)
    (goal : 31/27 ≤ M+Z+G)
    (cap : 12*M ≤ (10/3+δ-0.3*(b+d))^2)
    (zz : Z ≤ 8*b*e+12*c*d)
    (low : f+l=G) (ce0 : f^2 ≤ 4*c*e*G) (ff0 : l^2 ≤ d^2*G) :
    0.315 ≤ c ∧ c ≤ 0.352 ∧ 0 < e ∧ e ≤ 0.176 ∧
    3.33^2 ≤ 12*M ∧ M ≤ 25/27 ∧ 0.221 ≤ G ∧ G ≤ 0.224 ∧ l ≤ 0.474*d ∧
    4*c*e ≤ 2/9-2*(c-1/3)^2+0.352*δ-0.315*(b+3*d) := by
  have E : e=1/3+δ/4-b/4-c/2-3*d/4 := by linarith only [occ,sum]
  have z : Z ≤ 8*(b+d) := by
    linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1 by linarith only [E,defect,hb,hc,hd]) hb,
      mul_le_mul_of_nonneg_right (show c≤2/3 by linarith only [E,defect,hb,hd,he]) hd]
  have m : M ≤ 25/27 := by
    have q := pow_le_pow_left₀ (by linarith only [tiny,lo] : 0 ≤ 10/3+δ-0.3*(b+d))
      (show 10/3+δ-0.3*(b+d) ≤ 10/3 by linarith only [defect,hb,hd]) 2
    linarith only [q,cap]
  have g : 0.221 ≤ G := by linarith only [goal,m,z,tiny]
  have lg : G ≤ 4*c*e+2*l := by
    apply le_of_mul_le_mul_left _ (show 0<G by linarith only [g])
    rw [← low] at ce0 ⊢
    linarith only [ce0,sq_nonneg l]
  have ec : 4*c*e ≤ 2/9-2*(c-1/3)^2 := by
    rw [E]
    linarith only [mul_le_mul_of_nonneg_left defect hc,mul_nonneg hc hb,mul_nonneg hc hd]
  have capG : G ≤ 0.224 := by
    have p : d^2 ≤ 0.0001^2 := pow_le_pow_left₀ hd (by linarith only [tiny,hb]) 2
    linarith only [ff0,lg,ec,sq_nonneg (c-1/3),mul_le_mul_of_nonneg_right p hg,sq_nonneg (l-0.0005)]
  have l0 : l ≤ 0.474*d := by
    by_contra! h
    linarith only [ff0,mul_pos (sub_pos.mpr h) (show 0 < l+0.474*d by linarith only [hd,h]),
      mul_le_mul_of_nonneg_left capG (sq_nonneg d),sq_nonneg d]
  have c2 : 2*(c-1/3)^2 ≤ 0.0006 := by
    have p : Z ≤ 5*(b+d) := by
      have c0 : c ≤ 0.4 := by linarith only [ec,g,lg,l0,tiny,hb,sq_nonneg (c-0.4)]
      linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1/3 by linarith only [E,defect,hb,hc,hd]) hb,
        mul_le_mul_of_nonneg_right c0 hd,hb,hd]
    linarith only [p,goal,m,lg,l0,ec,tiny,hb,hd]
  have cl : 0.315 ≤ c := by linarith only [c2,sq_nonneg (c-0.315)]
  have cr : c ≤ 0.352 := by linarith only [c2,sq_nonneg (c-0.352)]
  refine ⟨cl,cr,by linarith only [E,tiny,cr,lo,hb],by linarith only [E,cl,defect,hb,hd],
    ?_,m,g,capG,l0,?_⟩
  · have u : Z ≤ 5*(b+d) := by
      linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1/3 by linarith only [E,defect,hb,hc,hd]) hb,
        mul_le_mul_of_nonneg_right cr hd,hb,hd]
    linarith only [u,goal,ec,lg,l0,hb,tiny,sq_nonneg (c-1/3)]
  · rw [E]
    linarith only [mul_le_mul_of_nonneg_right cr lo,mul_le_mul_of_nonneg_right cl
      (show 0 ≤ b+3*d by linarith only [hb,hd])]

end MAAT.Fock.Cap.AB
