import Orbit89.Flat
import Global.Natural

/- The sharp inequality for the error orthogonal to the Yang line.
   Sort the five nonnegative singular strengths and use their successive
   differences. Every monomial of the resulting quartic is nonnegative. -/
noncomputable section
namespace Better
open Purity16 CPair Finset YangOrbit Orbit89
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000

theorem ordered_certificate (p q r u v : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let a := p + q + r + u + v
    let b := q + r + u + v
    let c := r + u + v
    let d := u + v
    let S := a^2+b^2+c^2+d^2+v^2
    let P := a^4+b^4+c^4+d^4+v^4
    let H := a+b+c+d+v
    0 ≤ 140*P - 43*S^2 - 2*H^2*S + H^4 := by
  intro a b c d S P H
  have cert : 140*P - 43*S^2 - 2*H^2*S + H^4 =
      96*p^4 + 384*p^3*q + 384*p^3*r + 384*p^3*u +
      384*p^3*v + 492*p^2*q^2 + 992*p^2*q*r + 1000*p^2*q*u +
      1008*p^2*q*v + 416*p^2*r^2 + 848*p^2*r*u + 864*p^2*r*v +
      348*p^2*u^2 + 720*p^2*u*v + 288*p^2*v^2 + 216*p*q^3 +
      672*p*q^2*r + 696*p*q^2*u + 720*p*q^2*v + 536*p*q*r^2 +
      1160*p*q*r*u + 1248*p*q*r*v + 464*p*q*u^2 + 1056*p*q*u*v +
      432*p*q*v^2 + 80*p*r^3 + 312*p*r^2*u + 384*p*r^2*v +
      232*p*r*u^2 + 672*p*r*u*v + 288*p*r*v^2 + 144*p*u^2*v +
      144*p*u*v^2 + 108*q^4 + 448*q^3*r + 464*q^3*u +
      480*q^3*v + 536*q^2*r^2 + 1160*q^2*r*u + 1248*q^2*r*v +
      464*q^2*u^2 + 1056*q^2*u*v + 432*q^2*v^2 + 160*q*r^3 +
      624*q*r^2*u + 768*q*r^2*v + 464*q*r*u^2 + 1344*q*r*u*v +
      576*q*r*v^2 + 288*q*u^2*v + 288*q*u*v^2 + 60*r^4 +
      312*r^3*u + 384*r^3*v + 348*r^2*u^2 + 1008*r^2*u*v +
      432*r^2*v^2 + 432*r*u^2*v + 432*r*u*v^2 + 192*u^3*v +
      288*u^2*v^2 := by
    unfold H P S a b c d
    ring
  rw [cert]
  positivity

theorem projection_quartic (d : Fin 5 → ℝ) (nd : ∀ i, 0 ≤ d i) :
    let S := ∑ i, d i^2
    let P := ∑ i, d i^4
    let H := ∑ i, d i
    0 ≤ 140*P - 43*S^2 - 2*H^2*S + H^4 := by
  let e := Tuple.sort (fun i => -d i)
  let x := fun i => d (e i)
  have so : Antitone x := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -d i) h)
  have pos := ordered_certificate (x 0-x 1) (x 1-x 2) (x 2-x 3) (x 3-x 4) (x 4)
    (sub_nonneg.mpr (so (by decide))) (sub_nonneg.mpr (so (by decide)))
    (sub_nonneg.mpr (so (by decide))) (sub_nonneg.mpr (so (by decide))) (nd (e 4))
  dsimp only at pos ⊢
  rw [← Equiv.sum_comp e (fun i => d i^2),← Equiv.sum_comp e (fun i => d i^4),← Equiv.sum_comp e d]
  apply pos.trans_eq
  simp [Fin.sum_univ_succ,x]
  ring


/- If v is the least strength, write the strengths as v+xᵢ with at
   least one xᵢ=0. The mean of the other four strengths is m+v.
   A single nonnegative cubic-weighted square controls both higher moments. -/
theorem shifted_moments (x : Fin 5 → ℝ) (v : ℝ) (hx : ∀ i, 0 ≤ x i) (hv : 0 ≤ v) :
    let m := (∑ i, x i)/4
    let A := ∑ i, x i^2
    let P := ∑ i, (x i+v)^4
    0 < m →
    16*m^2*(5*v^4+16*m*v^3+6*v^2*A)+16*m*v*A^2+A^3 ≤ 16*m^2*P := by
  intro m A P hm
  have ha : 0 ≤ A := by unfold A; positivity
  have h : 0 ≤ ∑ i, x i*(4*m*x i-A)^2*(4*m*x i+2*A+16*m*v) := by
    refine sum_nonneg fun i _ => ?_
    have := hx i
    positivity
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*m by positivity)
  apply h.trans_eq
  have q (i : Fin 5) : x i*(4*m*x i-A)^2*(4*m*x i+2*A+16*m*v) =
      64*m^3*((x i+v)^4-6*v^2*x i^2-4*v^3*x i-v^4) +
      (-12*m*A^2-128*m^2*A*v)*x i^2 + (2*A^3+16*m*v*A^2)*x i := by ring
  simp only [q,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change 64*m^3*(P-6*v^2*A-4*v^3*(∑ i, x i)-(↑(5:ℕ):ℝ)*v^4) +
      (-12*m*A^2-128*m^2*A*v)*A + (2*A^3+16*m*v*A^2)*(∑ i, x i) = _
  rw [show ∑ i, x i = 4*m by unfold m; ring]
  ring

theorem scalar_moments (m v A P : ℝ) (hm : 0 < m) (hv : 0 ≤ v) (ha : 4*m^2 ≤ A)
    (hp : 16*m^2*(5*v^4+16*m*v^3+6*v^2*A)+16*m*v*A^2+A^3 ≤ 16*m^2*P) :
    let S := 5*v^2+8*m*v+A
    let H := 5*v+4*m
    (m+2*v)^2 * ((5*S-H^2)*(3*S+H^2)/10) ≤
      ((m+2*v)^2+6*(m+v)^2)*(2*P-2/5*S^2) := by
  intro S H
  let r := A-4*m^2
  have hr : 0 ≤ r := sub_nonneg.mpr ha
  have cert : 0 ≤ 4*r*(4*m^2+5*r)*(44*m^4+192*m^3*v+7*m^2*r+288*m^2*v^2+
      16*m*r*v+160*m*v^3+10*r*v^2) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 160*m^2 by positivity)
  have f := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 20*((m+2*v)^2+6*(m+v)^2) by positivity)
  unfold r at cert
  unfold S H
  linarith only [f,cert]

theorem ratio_from_deficit (v m S a b D : ℝ) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : 10*b*(4+a^2)^2 ≤ 16*(1-a^2)^2)
    (h : D ≤ b*S^2) (lo : (S-5*v^2)^2 ≤ 10*D) (hi : 4*(m+v)^2 + v^2 ≤ S) :
    a*(m+v) ≤ v := by
  have hs : 0 ≤ S := le_trans (by positivity) hi
  have h1 : ((S-5*v^2)*(4+a^2))^2 ≤ (4*(1-a^2)*S)^2 := by
    have q : (S-5*v^2)^2 ≤ 10*b*S^2 := by linarith only [lo,h]
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (4+a^2)),
      mul_le_mul_of_nonneg_right hab (sq_nonneg S)]
  have nonneg : 0 ≤ 4*(1-a^2)*S :=
    mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) hs
  have h2 := le_of_sq_le_sq h1 nonneg
  apply le_of_sq_le_sq _ hv
  linarith only [h2,mul_le_mul_of_nonneg_left hi (sq_nonneg a)]

end Better
#check Better.ordered_certificate
#print axioms Better.ordered_certificate
#check Better.projection_quartic
#print axioms Better.projection_quartic
#check Better.shifted_moments
#print axioms Better.shifted_moments
#check Better.scalar_moments
#print axioms Better.scalar_moments
#check Better.ratio_from_deficit
#print axioms Better.ratio_from_deficit
