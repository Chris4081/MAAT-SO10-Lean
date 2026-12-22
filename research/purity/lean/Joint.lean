import DiagonalCost
import Middle
noncomputable section
namespace Columns
set_option maxHeartbeats 6500000

-- Data in a fixed singular frame and at one unit test of the F0 F2 pairing.
-- z, u and v are moduli, off-diagonal column norms, and image norms.
structure Two (L U V j0 j2 b : ℝ) where
  x : Four
  a : Four
  k : Four
  lam : Four
  z : Four
  u : Four
  v : Four
  basis : Frame x a k L
  square : ∀ i, (lam i)^2=x i
  paid : ∀ i, R*(v i)^2 ≤ k i*(u i)^2+loss R (k i) (a i)*(z i)^2
  mass : V=∑ i, ((z i)^2+(u i)^2)
  prod : j2 ≤ (∑ i, lam i*z i)^2+∑ i, ((1-2*x i)*(z i)^2+(cap L-k i)*(u i)^2)
  cross : b^2 ≤ U*(∑ i, (v i)^2)
  first : j0 ≤ L*U
  nn : 0 ≤ U

theorem joint02 {L U V j0 j2 b : ℝ} (a : Two L U V j0 j2 b) :
    j0+j2+2*0.35*b ≤ cap L*(U+V) := by
  obtain ⟨x,a,k,lam,z,u,v,f,s,paid,mass,prod,cross,first,nn⟩ := a
  have t := account f lam z u v s paid
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← mass] at t
  have w : 2*0.35*b ≤ 0.6995*U+R*(∑ i, (v i)^2) := by
    have pos : 0 ≤ 0.6995*U+R*(∑ i, (v i)^2) := by unfold R; positivity
    apply le_of_sq_le_sq _ pos
    unfold R
    linarith only [cross,sq_nonneg (0.6995*U-(245/1399)*(∑ i, (v i)^2))]
  have m : L+0.6995 ≤ cap L := by unfold cap M; linarith only [le_abs_self (L-0.8)]
  linarith only [first,prod,t,w,mul_le_mul_of_nonneg_right m nn]

structure Sectors (L d j h : ℝ) where
  U : ℝ
  V : ℝ
  P : ℝ
  Q : ℝ
  j0 : ℝ
  j1 : ℝ
  j2 : ℝ
  b : ℝ
  m : ℝ
  s : ℝ
  t : ℝ
  left : Two L U V j0 j2 b
  sp : 0 < L ∧ 0 ≤ s ∧ 0 ≤ t ∧ t ≤ s ∧ L+s+t=1
  pos : 0 ≤ P ∧ 0 ≤ Q
  block : j1 ≤ g L s*P+g L t*Q
  weak : m ≤ P+Q
  strong : Q ≤ P → m^2 ≤ 4*P*Q
  total : d=U+V+P+Q
  split : j=j0+j1+j2
  pair : h ≤ 2*b+m

theorem support {L d j h : ℝ} (a : Sectors L d j h) :
    j+0.35*h ≤ (1.4995+|L-0.8|) * d := by
  obtain ⟨U,V,P,Q,j0,j1,j2,b,m,s,t,w,⟨hl,hs,ht,ord,sum⟩,⟨hp,hq⟩,blk,weak,strong,tot,split,pair⟩ := a
  have v := joint02 w
  have u := mid L s t 1.4995 0.35 P Q j1 m hl hs ht sum (by norm_num)
    (by norm_num) (by norm_num) hp hq blk weak strong ord
  unfold cap M at v
  rw [tot]
  linarith only [v,u,split,pair,mul_nonneg (abs_nonneg (L-0.8)) (add_nonneg hp hq)]

theorem cloud {d j h : ℝ} (a : Sectors 0.8 d j h) (hd : 0 ≤ d) :
    j+0.35*h ≤ 1.4995*d ∧ j+0.35*h ≤ 1.50015*d := by
  have u := support a
  rw [sub_self,abs_zero,add_zero] at u
  exact ⟨u,by linarith only [hd,u]⟩
#print axioms joint02
#print axioms support
#print axioms cloud
end Columns
