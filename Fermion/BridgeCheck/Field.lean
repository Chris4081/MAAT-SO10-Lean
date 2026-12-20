import BridgeCheck.Bounds
import EdgeCheck.Results
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MAAT.Bridge
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def even4 (X : Four) : Space := mix (E X) (A X) + oct0 (C X)
def deficit (X : Four) : ℝ :=
  (N (A X)+3*N (E X)+2*N (C X))^2/3 - en (even4 X) +
  4*N (C X)*N (E X)-en (J2 X)

lemma deficit_pos (X : Four) : 0 ≤ deficit X := by
  let Y := parityScale X 0
  have v0 : E Y = E X := by
    funext s; by_cases q : deg s.val = 0 <;> simp [Y,E,parityScale,Cut.block,q]
  have v2 : C Y = C X := by
    funext s; by_cases q : deg s.val = 2 <;> simp [Y,C,parityScale,Cut.block,q]
  have v4 : A Y = A X := by
    funext s; by_cases q : deg s.val = 4 <;> simp [Y,A,parityScale,Cut.block,q]
  have v3 : B Y = 0 := by
    funext s; by_cases q : deg s.val = 3 <;> simp [Y,B,parityScale,Cut.block,q]
  have v1 : F Y = 0 := by
    funext s; by_cases q : deg s.val = 1 <;> simp [Y,F,parityScale,Cut.block,q]
  have eq : core Y = even4 X := by
    have q : core Y = mix (E Y) (A Y) + mix (B Y) (F Y) + oct0 (C Y) := expansion4 Y
    rw [v0,v4,v1,v2,mix_zero,add_zero] at q
    exact q
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := components Y
  have t := optimal_weights 0 _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)
    (nn _) (nn _) (nn _) (nn _) (nn _) hx hy hz
  rw [← h,eq] at t
  change 12*en (even4 X) ≤ (2*N (A Y)+6*N (E Y)+
      ((3-0)*N (B Y)+(5-0)*N (F Y))+4*N (C Y))^2 at t
  rw [v4,v0,v3,v1,v2,show N 0=0 by simp [N,sqNorm,Q,e,pick]] at t
  have p : en (J2 X) ≤ 4*N (E X)*N (C X) := by_head X (C X)
  unfold deficit
  linarith only [t,p]

lemma bridge_residual (X : Four) :
    wedgeSq X ≤ en (even4 X)+en (J2 X)+Z X+2*bf X+2*ff X := by
  have a : core X - (1:ℝ) • mix (B X) (F X) = even4 X := by
    have t : core X = mix (E X) (A X)+mix (B X) (F X)+oct0 (C X) := expansion4 X
    rw [t,one_smul,even4]; abel
  have b : low X - (1:ℝ) • K X = J2 X := by
    have t : J2 X+K X=low X := by funext s;exact (separated X s).symm
    rw [← t,one_smul,add_sub_cancel_right]
  have t := expand_en (core X) (mix (B X) (F X)) 1
  have u := expand_en (low X) (K X) 1
  rw [a,br_flip] at t
  rw [b,br_flip,low_energy,energy2] at u
  unfold bf ff
  linarith only [t,u,en_pos (mix (B X) (F X)),en_pos (K X)]

lemma ff_cap {c e d g f l : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g)
    (tiny : d ≤ 0.0015) (ce0 : c*e ≤ 0.0561) (sum : f+l=g)
    (lo : f^2 ≤ 4*c*e*g) (hi : l^2 ≤ d^2*g) : l ≤ 0.48*d := by
  have m : g ≤ 4*c*e+2*l ∨ g=0 := by
    rcases hg.eq_or_lt with k|k
    · exact Or.inr k.symm
    left
    apply le_of_mul_le_mul_right _ k
    rw [← sum] at lo ⊢
    linarith only [lo,sq_nonneg l]
  have h : g ≤ 0.48^2 := by
    rcases m with k|k
    · linarith only [hi,k,ce0,sq_nonneg (l-0.001),mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd tiny 2) hg]
    rw [k]; norm_num
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_left h (sq_nonneg d)]

lemma cross_bounds {b c d e M y u v z : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (mc : M ≤ 0.965^2) (ce0 : c*e ≤ 0.0561)
    (bf0 : y^2 ≤ 4*b*d*M) (um : u ≤ 4*e*b) (vm : v ≤ 6*c*d)
    (zz : z^2 ≤ u*v) : 2*y ≤ 1.93*(b+d) ∧ 2*z ≤ 1.17*(b+d) := by
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [bf0,mul_le_mul_of_nonneg_left mc (mul_nonneg hb hd),sq_nonneg (b-d)]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [zz,mul_le_mul_of_nonneg_left vm hu,
      mul_le_mul_of_nonneg_right um (mul_nonneg hc hd),
      mul_le_mul_of_nonneg_right ce0 (mul_nonneg hb hd),sq_nonneg (b-d),mul_nonneg hb hd]

end MAAT.Fock.Cap.AB
