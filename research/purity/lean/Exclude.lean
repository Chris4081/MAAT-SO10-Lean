import Envelope
import Family
noncomputable section
namespace VB
open SharedJ
set_option maxHeartbeats 4400000

-- Young's inequality without dividing by the possibly vanishing factors.
theorem weighted (A B Z : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (bound : Z^2 ≤ 4*0.254*0.14*A*B) :
    Z ≤ 0.151*A+(0.254*0.14/0.151)*B := by
  by_contra! h
  have hp : 0 < Z+(0.151*A+(0.254*0.14/0.151)*B) := by linarith
  linarith only [bound,mul_pos (sub_pos.mpr h) hp,sq_nonneg (0.151*A-(0.254*0.14/0.151)*B)]

-- Actual squared projections x and w of the same functional on two orthogonal directions.
theorem exclude (L r j f ce x w X Y Z v : ℝ) (hi : L ≤ 1) (hr : r^2 ≤ L*(1-L))
    (parts : Pieces L (1+r) 0.14 j f)
    (xcap : x ≤ 0.212-0.19) (bessel : x+w ≤ 0.212*L)
    (hx : X^2 ≤ 4*0.0796*x) (hy : Y^2 ≤ 4*0.0054*w)
    (ce0 : ce^2 ≤ 0.254*0.085) (yy : 0.32 ≤ 2*ce+f) (ff : f ≤ 0.14)
    (jn : 0 ≤ j) (fam : Family (Z^2/(4*0.254*0.14)) (j/0.14) (ce^2/(0.254*0.085)))
    (pos : 0 ≤ v) (hv : v ≤ X+Y+Z) : v < 0.57550 ∧ (58:ℝ)+27*(0.886^2+v^2+0.32^2) < 90.9021 := by
  have roof := support parts _ _ (by norm_num) (line L r hr hi)
  have f1 := fam 0.17 (by norm_num) (by norm_num)
  let A := 0.83*(j/0.14)+0.34
  let B := 1-0.17/1.17*(ce^2/(0.254*0.085))
  have hz : Z ≤ 0.151*A+(0.254*0.14/0.151)*B := by
    apply weighted
    · unfold A; positivity
    · unfold B; norm_num at ce0 ⊢; linarith
    · unfold A B
      norm_num at f1 ⊢
      linarith only [f1]
  have cy := pow_le_pow_left₀ (show 0 ≤ 0.32-f by linarith) (show 0.32-f ≤ 2*ce by linarith) 2
  unfold A B at hz
  norm_num at hz hx hy xcap bessel roof cy
  have z : v < 0.57550 := by
    linarith only [hv,hx,hy,bessel,xcap,hz,roof,cy,
      sq_nonneg (f-92179489/980000000),sq_nonneg (X-0.0837),sq_nonneg (Y-114480/1867417)]
  exact ⟨z,by linarith only [pow_le_pow_left₀ pos z.le 2]⟩
#print axioms weighted
#print axioms exclude
end VB
