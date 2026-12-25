import Proj91.Weights

/-! Convexity reduces each strip in the output v and the occupation L
to four values. No discretization of either variable is assumed. -/
noncomputable section
namespace Proj90.Adapt
open Fock16 Purity16 FourCut
open CPair (occ)
set_option maxHeartbeats 4400000

def score (E l h t L v : ℝ) :=
  (E-l*L-h*(2*((3.1835-L)*(25/11))-L)-t*v)^2 + v^2/2 + (4-L)^2/8
def cap : ℝ := 109/90 - 0.00001

lemma acrossL {E l h t L v : ℝ} (low : 2.5745 ≤ L) (hi : L ≤ 2.597)
    (a : score E l h t 2.5745 v ≤ cap) (b : score E l h t 2.597 v ≤ cap) :
    score E l h t L v ≤ cap := by
  unfold score at *
  have den := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg den (sq_nonneg (l-h*(50/11+1))),den]

lemma acrossV {E l h t L v a b : ℝ} (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (p : score E l h t L a ≤ cap) (q : score E l h t L b ≤ cap) :
    score E l h t L v ≤ cap := by
  unfold score at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr va),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ t^2+1/2 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

theorem corners (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.5745 ≤ occupation x) (hi : occupation x ≤ 2.597)
    (mixed : 3.1835 ≤ occupation x + 0.44*(occ x 0 + occ x 1))
    (E l h t a b : ℝ) (hp : 0 ≤ h) (ab : a < b) (va : a ≤ Vout x) (vb : Vout x ≤ b)
    (line : M x + t*Vout x ≤ E-l*occupation x-h*(2*(occ x 0+occ x 1)-occupation x))
    (p : score E l h t 2.5745 a ≤ cap) (q : score E l h t 2.597 a ≤ cap)
    (r : score E l h t 2.5745 b ≤ cap) (s : score E l h t 2.597 b ≤ cap) :
    CPair.wt (CPair.coeff x) < 109/90 := by
  have pm : M x ≤ E-l*occupation x-h*(2*((3.1835-occupation x)*(25/11))-occupation x)-t*Vout x := by
    linarith only [line,mul_le_mul_of_nonneg_left mixed hp]
  have m0 : 0 ≤ M x := norm_nonneg _
  have bound := acrossV ab va vb (acrossL low hi p q) (acrossL low hi r s)
  obtain ⟨_,_,_,w,j,_⟩ := four x hx unit
  unfold score cap at bound
  linarith only [w,j,bound,pow_le_pow_left₀ m0 pm 2]

end Proj90.Adapt
#print axioms Proj90.Adapt.acrossL
#print axioms Proj90.Adapt.acrossV
#print axioms Proj90.Adapt.corners
