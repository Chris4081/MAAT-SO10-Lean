import EdgeCheck.Rows
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Initial sector and edge estimates. -/
lemma reach_rough {a b c d e M Z G f l δ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (_hz : 0 ≤ Z) (hg : 0 ≤ G)
    (sum : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3-δ)
    (lo : 0 ≤ δ) (defect : δ ≤ 0.03*(b+d)) (tiny : b+d ≤ 0.003)
    (goal : 31/27 ≤ M+Z+G)
    (cap : 12*M ≤ (10/3+δ-0.3*(b+d))^2)
    (zz : Z ≤ 8*b*e+12*c*d)
    (low : f+l=G) (ce0 : f^2 ≤ 4*c*e*G) (ff0 : l^2 ≤ d^2*G) :
    0.23 ≤ c ∧ c ≤ 0.44 ∧ 0 < e ∧ 3.30^2 ≤ 12*M ∧ M ≤ 25/27 ∧
    0.206 ≤ G ∧ G ≤ 0.225 ∧ 0.2 ≤ 4*c*e ∧ G ≤ 4*c*e+2*l := by
  have E : e=1/3+δ/4-b/4-c/2-3*d/4 := by linarith only [occ,sum]
  have z : Z ≤ 8*(b+d) := by
    linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1 by linarith only [E,defect,hb,hc,hd]) hb,
      mul_le_mul_of_nonneg_right (show c≤2/3 by linarith only [E,defect,hb,hd,he]) hd]
  have m : M ≤ 25/27 := by
    have q := pow_le_pow_left₀ (by linarith only [tiny,lo] : 0 ≤ 10/3+δ-0.3*(b+d))
      (show 10/3+δ-0.3*(b+d) ≤ 10/3 by linarith only [defect,hb,hd]) 2
    linarith only [q,cap]
  have g0 : 0.198 ≤ G := by linarith only [goal,m,z,tiny]
  have lg : G ≤ 4*c*e+2*l := by
    apply le_of_mul_le_mul_left _ (show 0<G by linarith only [g0])
    rw [← low] at ce0 ⊢
    linarith only [ce0,sq_nonneg l]
  have ec : 4*c*e ≤ 2/9-2*(c-1/3)^2 := by
    rw [E]
    linarith only [mul_le_mul_of_nonneg_left defect hc,mul_nonneg hc hb,mul_nonneg hc hd]
  have capG : G ≤ 0.226 := by
    have p : d^2 ≤ 0.003^2 := pow_le_pow_left₀ hd (by linarith only [tiny,hb]) 2
    linarith only [ff0,lg,ec,sq_nonneg (c-1/3),mul_le_mul_of_nonneg_right p hg,sq_nonneg (l-0.0015)]
  have l0 : l ≤ 0.476*d := by
    by_contra! h
    linarith only [ff0,mul_pos (sub_pos.mpr h) (show 0 < l+0.476*d by linarith only [hd,h]),
      mul_le_mul_of_nonneg_left capG (sq_nonneg d),sq_nonneg d]

  have cc : c ≤ 0.46 := by linarith only [ec,g0,lg,l0,tiny,hb,sq_nonneg (c-0.46)]
  have zz0 : Z ≤ 5.52*(b+d) := by
    linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1/3 by linarith only [E,defect,hb,hc,hd]) hb,
      mul_le_mul_of_nonneg_right cc hd,hb]
  have cc1 : c ≤ 0.44 := by
    linarith only [ec,goal,m,zz0,lg,l0,tiny,hb,sq_nonneg (c-0.44)]
  have zz1 : Z ≤ 5.28*(b+d) := by
    linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1/3 by linarith only [E,defect,hb,hc,hd]) hb,
      mul_le_mul_of_nonneg_right cc1 hd,hb]
  have g : 0.206 ≤ G := by linarith only [goal,m,zz1,tiny]
  have cl : 0.23 ≤ c := by linarith only [ec,g,lg,l0,tiny,hb,sq_nonneg (c-0.23)]
  have cr : c ≤ 0.44 := by linarith only [ec,g,lg,l0,tiny,hb,sq_nonneg (c-0.44)]
  have p : Z ≤ 5.28*(b+d) := by
    linarith only [zz,mul_le_mul_of_nonneg_left (show e≤1/3 by linarith only [E,defect,hb,hc,hd]) hb,
      mul_le_mul_of_nonneg_right cr hd,hb]
  have g1 : G ≤ 0.224 := by
    have e' : 4*c*e=2/9-2*(c-1/3)^2+c*(δ-b-3*d) := by rw [E];ring
    linarith only [e',lg,l0,hb,tiny,sq_nonneg (c-1/3),
      mul_le_mul_of_nonneg_right cl hd,
      mul_le_mul_of_nonneg_left (show δ≤b+0.03*d by linarith only [defect,hb]) hc]
  exact ⟨cl,cr,by linarith only [E,tiny,cr,lo,hb],
    by linarith only [p,goal,g1,tiny],m,g,by linarith only [g1],
    by linarith only [lg,g,l0,hb,tiny],lg⟩

end MAAT.Fock.Cap.AB
