import Purity.PairShape
import MAATSO10.TenResult

noncomputable section
namespace MAAT.Fermion
open MAAT.Fock MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000

/-- Pair square in hole coordinates, including its creation identity. -/
def paired (X : Four) : Prop :=
  ∃ w : Coeff, skew w ∧ norm2 w = 9/5 ∧
    (∀ i j, ∑ k, w i k * w j k = if i=j then (9:ℝ)/25 else 0) ∧
    (∃ k : ℝ, k^2=125/648 ∧ eat X full = k • make w (make w full)) ∧
    make w (eat X full) = (9/5:ℝ) • amp0 X

theorem pair_shape (X : Four) (n : N X=1) (mx : wedgeSq X=9/5) : paired X := by
  obtain ⟨w,hw,eq,nw⟩ := two_holes (oct0_level X)
  rw [oct_norm,mx] at nw
  let x := eat X full
  let y := kill w x
  have ex : en x = 1 := (dual4_norm X).trans n
  have hx : holes.level 4 x := level4 X
  have hy : holes.level 2 y := lower_two (n:=2) w hx
  have ax : br (make w x) (amp0 X) = 9/5 := by
    unfold x
    rw [← eat_make,eq,← oct_br,← en,oct_norm,mx]
  have ay : br (make w y) x = en y := dual_pair w y x
  have upper := four_cost hw hx
  rw [ex,nw] at upper
  have lower := br_cs (make w x) (amp0 X)
  rw [ax,amp_norm,n] at lower
  have l : 72/25 ≤ en y := by unfold y; linarith only [lower,upper]
  have c := br_cs (make w y) x
  rw [ay,ex] at c
  have a := two_cost hw hy
  have b := two_kill hw hy
  rw [nw] at a b
  have u : en (make w y) ≤ 72/25 * en y := by linarith only [a,b]
  have ey : en y = 72/25 := by nlinarith only [c,l,u]
  have em : en (make w y) = (72/25)^2 := by rw [ey] at c u; linarith only [c,u]
  obtain ⟨gram,r,rs,yr⟩ := norm_rows hw nw hy ey em
  refine ⟨w,hw,nw,gram,⟨r*25/72,by linarith only [rs],?_⟩,?_⟩
  · have align := norm_align (make w y) x (72/25) (by rw [em,ex,mul_one])
      (by rw [ay,ey,ex,mul_one])
    change makeLin w y = _ at align
    rw [yr,map_smul] at align
    change r • make w (make w full) = (72/25:ℝ) • x at align
    change x = _
    rw [show r*25/72 = 25/72*r by ring,mul_smul,align,smul_smul]
    norm_num
  · change make w x = _
    apply norm_align
    · rw [amp_norm,n]
      change en (make w x) ≤ 9/5*1 + en y/2 at upper
      linarith only [upper,ey]
    · rw [ax,amp_norm,n,mul_one]

theorem real_classification (X : Four) (n : N X=1) :
    36*p₂ X=1+20*p₁ X ↔ Orbit 1 X ∨ paired X := by
  constructor
  · intro h
    rcases endpoints n h with a|a
    · left
      apply zero_defect (by norm_num : (0:ℝ)<1) X (by simpa using n)
      linarith only [(identities X n).1,a.1]
    · right
      apply pair_shape X n
      linarith only [(identities X n).2,a.1,a.2]
  rw [equality X n]
  rintro (sl|pr)
  · linarith only [(on_orbit sl).2.2,exterior_identity X,exterior_nonneg X,wedge_three_quarters X]
  obtain ⟨w,hw,nw,_,_,e⟩ := pr
  have t := br_cs (oct0 X) (make w full)
  rw [oct_br,eat_make,e,br_smul,← en,amp_norm,n,oct_norm,full_make hw,nw] at t
  have d := Cone.defect_cap X
  rw [n] at d
  linarith only [d,t,wedge_three_quarters X]

end MAAT.Fermion
