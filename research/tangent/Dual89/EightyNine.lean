import Dual89.Planes

/-! Convexity reduces each strip in the output v and the occupation L
to four values. No discretization of either variable is assumed. -/
noncomputable section
namespace Dual89.EightyNine
open Dual89.Planes
open Fock16 Purity16 FourCut
open CPair (occ)
set_option maxHeartbeats 4400000

def score (E l h t L v : ℝ) :=
  (E-l*L-h*(10.825-4*L)-t*v)^2 + v^2/2 + (4-L)^2/8
def cap : ℝ := 31/27 - 0.000001

lemma acrossL {E l h t L v : ℝ} (low : 2.6 ≤ L) (hi : L ≤ (8/3))
    (a : score E l h t 2.6 v ≤ cap) (b : score E l h t (8/3) v ≤ cap) :
    score E l h t L v ≤ cap := by
  unfold score at *
  have den := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr low),
    mul_nonneg den (sq_nonneg (l-h*(4))),den]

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
    (low : 2.6 ≤ occupation x) (hi : occupation x ≤ (8/3))
    (mixed : 10.825 ≤ 3*occupation x + 2*(occ x 0 + occ x 1))
    (E l h t a b : ℝ) (hp : 0 ≤ h) (ab : a < b) (va : a ≤ Vout x) (vb : Vout x ≤ b)
    (line : M x + t*Vout x ≤ E-l*occupation x-h*(2*(occ x 0+occ x 1)-occupation x))
    (p : score E l h t 2.6 a ≤ cap) (q : score E l h t (8/3) a ≤ cap)
    (r : score E l h t 2.6 b ≤ cap) (s : score E l h t (8/3) b ≤ cap) :
    CPair.wt (CPair.coeff x) < 31/27 := by
  have pm : M x ≤ E-l*occupation x-h*(10.825-4*occupation x)-t*Vout x := by
    linarith only [line,mul_le_mul_of_nonneg_left mixed hp]
  have m0 : 0 ≤ M x := norm_nonneg _
  have bound := acrossV ab va vb (acrossL low hi p q) (acrossL low hi r s)
  obtain ⟨_,_,_,w,j,_⟩ := four x hx unit
  unfold score cap at bound
  linarith only [w,j,bound,pow_le_pow_left₀ m0 pm 2]

theorem exclude (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (low : 2.6 ≤ occupation x) (hi : occupation x ≤ (8/3))
    (mixed : 10.825 ≤ 3*occupation x + 2*(occ x 0 + occ x 1)) :
    CPair.wt (CPair.coeff x) < 31/27 := by
  have v0 : 0 ≤ Vout x := Real.sqrt_nonneg _
  have vb : Vout x ≤ 0.71 := by
    obtain ⟨hl,_,_,_,q,_⟩ := four x hx unit
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left low 4) 2
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,h,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.21 with h0|h0
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ v0 h0 (plane0 x hx unit) <;> norm_num [score,cap]
  rcases le_or_gt (Vout x) 0.38 with h1|h1
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h0.le h1 (plane1 x hx unit) <;> norm_num [score,cap]
  rcases le_or_gt (Vout x) 0.47 with h2|h2
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h1.le h2 (plane2 x hx unit) <;> norm_num [score,cap]
  rcases le_or_gt (Vout x) 0.56 with h3|h3
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h2.le h3 (plane3 x hx unit) <;> norm_num [score,cap]
  rcases le_or_gt (Vout x) 0.61 with h4|h4
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h3.le h4 (plane4 x hx unit) <;> norm_num [score,cap]
  rcases le_or_gt (Vout x) 0.648 with h5|h5
  · apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h4.le h5 (plane5 x hx unit) <;> norm_num [score,cap]
  apply corners x hx unit low hi mixed _ _ _ _ _ _ _ _ h5.le vb (plane6 x hx unit) <;> norm_num [score,cap]

end Dual89.EightyNine
#print axioms Dual89.EightyNine.exclude
