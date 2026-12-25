import Orbit89.Strips
import Orbit89.Price

/- Keep the square lost when bounding the product of the two outer
   sectors, and a positive charge on both odd sectors. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 4800000

theorem scalar_balance {a b c d e K Lambda m r z y η L : ℝ}
    (h : High15.Data a b c d e K Lambda m r z y η)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e)
    (bound : 3*K^2 ≤ 4*c^2)
    (id : 2*a+3*b+4*c+5*d+6*e = 6-L) (lo : 2 ≤ L) (big : 6.5 ≤ 6-L+Real.sqrt 12*m) :
    13/72*(b+d+1.5*(a-3*e)^2) ≤ (6-L)^2/12 - m^2 := by
  obtain ⟨U,R,x,P,Q,u,w,p,q,re,uu,ww,pp,_,_,_,pm,qm,tot⟩ := h.cost
  have a0 := h.na
  have d0 := h.nd
  have rt : (Real.sqrt 12)^2 = 12 := Real.sq_sqrt (by norm_num)
  have ae := mul_nonneg a0 (show 0 ≤ e-U by linarith only [re,ww,sq_nonneg w])
  have ap : Real.sqrt 12 * P ≤ 2*a + 6*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [pm,ae,sq_nonneg (2*a-6*e)]
  have ap' : Real.sqrt 12 * P + (a-3*e)^2/2 ≤ 2*a + 6*e := by
    have ub : 2*a+6*e+Real.sqrt 12*P ≤ 8 := by linarith only [ap,id,lo,b0,c0,d0]
    have prod := mul_le_mul_of_nonneg_right ub (sub_nonneg.mpr ap)
    have pq : (Real.sqrt 12*P)^2 ≤ 48*a*e := by
      rw [mul_pow,rt];linarith only [pm,ae]
    linarith only [prod,pq]
  have bq : Real.sqrt 12 * Q ≤ 8/3*b + 4.5*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    have dx := mul_nonneg d0 (show 0 ≤ x by linarith only [pp,sq_nonneg p])
    linarith only [qm,dx,sq_nonneg (8/3*b-4.5*d)]
  have ck : Real.sqrt 12 * K ≤ 4*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [bound]
  have g : (b+d+1.5*(a-3*e)^2)/3 ≤ 6-L-Real.sqrt 12*m := by
    linarith only [id,ap',bq,ck,mul_le_mul_of_nonneg_left tot (Real.sqrt_nonneg 12),d0,sq_nonneg (a-3*e)]
  have sq : (Real.sqrt 12*m)^2 = 12*m^2 := by rw [mul_pow,rt]
  linarith only [sq,mul_le_mul g big (by norm_num) (le_trans (by positivity) g)]

def massError (x : Space) :=
  mass first x 1 + mass first x 3 + 1.5*(mass first x 0-3*mass first x 4)^2

theorem mass_balance (x : Space) (hx : grade 4 x) (n : ‖x‖^2 = 1)
    (lo : 2 ≤ occupation x) (big : 6.5 ≤ 6-occupation x+Real.sqrt 12*M x) :
    13/72 * massError x ≤ (6-occupation x)^2/12 - M x^2 := by
  obtain ⟨_,_,_,h,_⟩ := Geom16.transfer x hx
  have id : 2*mass first x 0+3*mass first x 1+4*mass first x 2+
      5*mass first x 3+6*mass first x 4 = 6-occupation x := by
    linarith only [spent x,total_mass first x,n]
  exact scalar_balance h (nonneg x 1) (nonneg x 2) (nonneg x 4) (projection x hx) id lo big

theorem mass_pos (x : Space) : 0 ≤ massError x :=
  add_nonneg (add_nonneg (nonneg x 1) (nonneg x 3)) (by positivity)

theorem tightV {m v L : ℝ} (d : BFProj.Data m v L) (m0 : 0 ≤ m)
    (v0 : 0 ≤ v) (vb : v ≤ 0.08) (lo : 2.66 ≤ L) (hi : L ≤ 8/3) :
    m^2+0.57*v^2 ≤ (6-L)^2/12 := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := Dual89.curve (Real.sqrt_pos.mpr (by norm_num)) rr d
    (show 0 ≤ 2*v by positivity) (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-1.028*v^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right lo (sq_nonneg v),sq_nonneg v]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v]

def slack (x : Space) := Dual89.cap (occupation x) - CPair.wt (CPair.coeff x)

theorem frame_balance (x : Space) (hx : grade 4 x) (n : ‖x‖^2 = 1)
    (lo : 2.66 ≤ occupation x) (hi : occupation x ≤ 8/3)
    (g : slack x ≤ 0.000048) :
    massError x + Vout x ^ 2 ≤ 60 * slack x := by
  obtain ⟨hl,_,_,w,q,_⟩ := four x hx n
  have sq4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have vb : Vout x ≤ 0.706 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,sq_nonneg (Yout x),sq4]
  have data := BFProj.coupled x hx n
  have j := joint508 (M x) (Vout x) (occupation x) (by linarith only [lo]) hi
    (norm_nonneg _) (Real.sqrt_nonneg _) vb data
  unfold slack Dual89.cap at g ⊢
  have v : Vout x ≤ 0.08 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,g,j,w]
  have f := tightV data (norm_nonneg _) (Real.sqrt_nonneg _) v lo hi
  have big : 19/6 ≤ Real.sqrt 12*M x := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ M x from norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    linarith only [g,w,q,pow_le_pow_left₀ (show 0 ≤ Vout x from Real.sqrt_nonneg _) v 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6-8/3) (sub_le_sub_left hi 6) 2]
  have b := mass_balance x hx n (by linarith only [lo]) (by linarith only [hi,big])
  linarith only [b,f,w,q,sq_nonneg (Vout x)]

end Orbit89
#check Orbit89.scalar_balance
#print axioms Orbit89.scalar_balance
#check Orbit89.mass_balance
#print axioms Orbit89.mass_balance
#check Orbit89.mass_pos
#print axioms Orbit89.mass_pos
#check Orbit89.tightV
#print axioms Orbit89.tightV
#check Orbit89.frame_balance
#print axioms Orbit89.frame_balance
