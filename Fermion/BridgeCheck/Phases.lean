import BridgeCheck.Witness
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000
open Complex

/-- Two inner complementary blades, the orientation sign already included in the second.
    Formula before division by sqrt 2. -/
def first (a b : ℂ) := a + Complex.I*b
def second (a b : ℂ) := a - Complex.I*b
theorem inner_pair (a b c d : ℂ) :
    (first a b * second c d + second a b * first c d)/2 = a*c+b*d ∧
    (normSq (first a b)+normSq (second a b))/2 = normSq a+normSq b := by
  constructor
  · unfold first second
    linear_combination -(b*d)*(Complex.I_sq)
  · simp only [first,second,Complex.normSq_apply,Complex.add_re,Complex.add_im,
       Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring

/-- Reconstruction on the real slice gives the correct *complex* signed pairing,
    not just its absolute value. -/
theorem signed_target (s : Central) (p : 0 < retained s) :
    (∑ i : Fin 3, first (target s i.castSucc.castSucc.castSucc) (target s i.succ.succ.succ) *
                  second (target s i.castSucc.castSucc.castSucc) (target s i.succ.succ.succ)) = (1:ℂ)/9 := by
  have n := witness_norm s p
  have k : ∑ i, (target s i)^2 = 1/9 := by rw [← Finset.mul_sum] at n; linarith
  have single (a b : ℝ) : first a b*second a b=((a^2+b^2:ℝ):ℂ) := by
    have e := (inner_pair a b a b).1
    push_cast
    linear_combination e
  simp only [single]
  have z : ((∑ i, (target s i)^2 : ℝ):ℂ) = (1:ℂ)/9 := by rw [k];norm_num
  push_cast at z ⊢
  simp only [Fin.sum_univ_succ] at z ⊢
  norm_num at z ⊢
  rw [show (((2 : Fin 3).castSucc).castSucc).castSucc = (2:Fin 6) by decide]
  linear_combination z

structure CRow where
  x : ℂ
  y : ℂ
  z : ℂ
def realPart (r : CRow) : Row := ⟨r.x.re,r.y.re,r.z.re⟩
def imagPart (r : CRow) : Row := ⟨r.x.im,r.y.im,r.z.im⟩
def ns (r : CRow) := normSq r.x+normSq r.y+normSq r.z
def pr (l : Frame3) (r : CRow) := (l.x:ℂ)*r.x+l.y*r.y+l.z*r.z
def cq (l : Frame3) (r : CRow) := 2*((l.x:ℂ)*r.y*r.z+l.y*r.x*r.z+l.z*r.x*r.y)
def cv (l : Frame3) (r s : CRow) := 2*((l.x:ℂ)*r.x*s.x+l.y*r.y*s.y+l.z*r.z*s.z)
def reverseIm (s : CRow) : Row := ⟨-s.x.im,-s.y.im,-s.z.im⟩
theorem signs_complex (l : Frame3) (r s : CRow) :
    ns r=sq (realPart r)+sq (imagPart r) ∧
    (cq l r).re=triple (vec l) (realPart r)-triple (vec l) (imagPart r) ∧
    normSq (pr l r)=(prod (vec l) (realPart r))^2+(prod (vec l) (imagPart r))^2 ∧
    (cv l r s).re=off l (realPart r) (realPart s)+off l (imagPart r) (reverseIm s) ∧
    sq (reverseIm r)=sq (imagPart r) := by
  simp [ns,sq,realPart,imagPart,reverseIm,vec,triple,prod,off,pr,cq,cv,Complex.normSq_apply]
  all_goals repeat' first | constructor | ring1
end MAAT.Bridge
#print axioms MAAT.Bridge.inner_pair
#print axioms MAAT.Bridge.signed_target
#print axioms MAAT.Bridge.signs_complex
