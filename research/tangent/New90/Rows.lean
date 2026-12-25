import Global.Four
import Global.Axis

/-! Scale one arbitrary orbital. The change in the squared norm of the
largest block can be bounded from below by the full complementary row.
Pricing two orbitals separately allows us to sum the two inequalities
without retaining their individual occupations. -/
noncomputable section
namespace New90
open Fock16 Purity16 Finset DeletionFock16
open CPair (occ remW dil)
open FourCut (M Vout Yout occupation)
set_option maxHeartbeats 2600000

theorem upper_entry (x : Space) (i j k : Orb) (h : ℝ) (hn : 0 ≤ h) :
    ‖DeletionFock16.coeff (dil x i (Real.sqrt (1+h))) j k‖^2 ≤
      (1+h) * ‖DeletionFock16.coeff x j k‖^2 := by
  change ‖CPair.coeff _ k j‖^2 ≤ (1+h)*‖CPair.coeff x k j‖^2
  rw [CPair.dil_coeff]
  split
  · exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hn])
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (by linarith only [hn])]

theorem lower_projection (x : Space) (i : Orb) (h : ℝ) (hn : 0 ≤ h) :
    (1+h)*(M x)^2 - h*remW x i ≤ (M (dil x i (Real.sqrt (1+h))))^2 := by
  let y := dil x i (Real.sqrt (1+h))
  have v : Vout y ^ 2 ≤ (1+h)*Vout x ^ 2 := by
    rw [FourCut.v_sq,FourCut.v_sq,vn,vn,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun k _ => upper_entry _ _ _ _ _ hn
  have t : Yout y ^ 2 ≤ (1+h)*Yout x ^ 2 := by
    rw [FourCut.y_sq,FourCut.y_sq,yn,yn,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun k _ => upper_entry _ _ _ _ _ hn
  have w : CPair.wt (CPair.coeff y) =
      (1+h)*CPair.wt (CPair.coeff x) - h*remW x i := by
    rw [CPair.dil_W,Real.sq_sqrt (show 0 ≤ 1+h by linarith only [hn]),remW]
    ring
  rw [FourCut.split y,FourCut.split x] at w
  change _ ≤ (M y)^2
  linarith only [w,v,t]

theorem single (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (i : Orb) (h : ℝ) (hn : 0 ≤ h) :
    12*((1+h)*(M x)^2 - h*remW x i) ≤ (6-occupation x+6*h*occ x i)^2 := by
  let y := dil x i (Real.sqrt (1+h))
  have hi : occupation x ≤ occupation y := by
    unfold occupation
    refine sum_le_sum fun j _ => ?_
    unfold y
    rw [CPair.dil_occ,Real.sq_sqrt (show 0 ≤ 1+h by linarith only [hn]),add_sub_cancel_left]
    exact le_add_of_nonneg_right (mul_nonneg hn (sum_nonneg fun s _ => by
      split <;> first | exact sq_nonneg _ | exact le_rfl))
  have n : ‖y‖^2 = 1+h*occ x i := by
    rw [CPair.dil_norm,unit,Real.sq_sqrt (show 0 ≤ 1+h by linarith only [hn]),add_sub_cancel_left]
  have z : 0 ≤ 6*‖y‖^2 - occupation y := by
    linarith only [sq_nonneg ‖y‖,FourCut.spent y,FourCut.nonneg y 1,FourCut.nonneg y 2,
      FourCut.nonneg y 3,FourCut.nonneg y 4]
  refine le_trans (mul_le_mul_of_nonneg_left (lower_projection x i h hn) (by norm_num : (0:ℝ) ≤ 12)) ?_
  exact (FourCut.m_bound y (CPair.dil_grade _ hx _ _)).trans
    (pow_le_pow_left₀ z (by linarith only [hi,n]) 2)

theorem priced (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (i : Orb) (δ : ℝ) (d0 : 0 ≤ δ) :
    12*((occ x i+δ)*(M x)^2 - δ*remW x i) ≤ (6-occupation x+6*δ)^2*occ x i := by
  have z : 0 ≤ occ x i := sq_nonneg _
  rcases z.eq_or_lt with q|q
  · have c := CPair.incident x hx i
    rw [←q,mul_zero,zero_mul] at c
    have e : (M x)^2 ≤ remW x i := by
      unfold remW
      linarith only [c,FourCut.split x,sq_nonneg (Vout x),sq_nonneg (Yout x)]
    rw [←q,mul_zero,zero_add]
    linarith only [mul_le_mul_of_nonneg_left e d0]
  have e := single x hx unit i (δ/occ x i) (div_nonneg d0 z)
  rw [mul_assoc (6:ℝ),div_mul_cancel₀ _ q.ne'] at e
  have b := mul_le_mul_of_nonneg_right e z
  have c := div_mul_cancel₀ δ q.ne'
  linarith only [b,congrArg (fun t => t*(M x)^2) c,congrArg (fun t => t*remW x i) c]

theorem combined (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1) (δ : ℝ) (d0 : 0 ≤ δ) :
    12*((occ x 8+occ x 9+2*δ)*(M x)^2 - δ*(remW x 8+remW x 9)) ≤
      (6-occupation x+6*δ)^2*(occ x 8+occ x 9) := by
  linarith only [priced x hx unit 8 δ d0,priced x hx unit 9 δ d0]

end New90
#print axioms New90.lower_projection
#print axioms New90.single
#print axioms New90.priced
#print axioms New90.combined
