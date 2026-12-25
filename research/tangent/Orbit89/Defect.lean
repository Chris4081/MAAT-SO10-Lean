import Orbit89.Cost
import Orbit89.Polar

/- Unnormalised quantitative balance. All projections below are formed from
   one complex field. No equality or nonvanishing hypothesis is used. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut
open scoped InnerProductSpace
set_option maxHeartbeats 4800000

def yangDeficit (x : Space) := (9/5)*(‖x‖^2)^2 - CPair.wt (CPair.coeff x)

def spread (x : Space) := ∑ i, (CPair.occ x i - (2/5)*‖x‖^2)^2

def vectorError (x : Space) :=
  ‖(5:ℝ) • TopMap16.top (shrink x) - (3:ℝ) • TopMap16.top x‖^2

theorem spread_sum (x : Space) (hx : grade 4 x) :
    spread x = (∑ i, CPair.occ x i ^ 2) - 8/5*(‖x‖^2)^2 := by
  have tr : ∑ i, CPair.occ x i = 4*‖x‖^2 := by
    simpa only [CPair.occ,Nat.cast_ofNat] using trace_take x hx
  unfold spread
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,tr,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num [Orb]
  ring

theorem yang_stability (x : Space) (hx : grade 4 x) :
    3/4 * spread x ≤ yangDeficit x := by
  have tr : ∑ i, CPair.occ x i = 4*‖x‖^2 := by
    simpa only [CPair.occ,Nat.cast_ofNat] using trace_take x hx
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => CPair.incident x hx i
  simp only [CPair.count_inc,mul_sub,Finset.sum_sub_distrib,mul_assoc,
    ← Finset.mul_sum,← Finset.sum_mul,tr,← pow_two] at h
  rw [yangDeficit,spread_sum x hx]
  linarith only [h]

theorem yang_nonneg (x : Space) (hx : grade 4 x) : 0 ≤ yangDeficit x :=
  le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (yang_stability x hx)

theorem weighted_error (X Y : TopMap16.Target) :
    ‖X‖^2 + 1/6*‖(5:ℝ) • Y - (3:ℝ) • X‖^2 = 5/3*‖Y‖^2 + 5/2*‖X-Y‖^2 := by
  rw [norm_sub_sq (𝕜:=ℝ),norm_sub_sq (𝕜:=ℝ),real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Y X, norm_smul,norm_smul]
  norm_num
  ring

theorem defect_balance (x : Space) (hx : grade 4 x) :
    CPair.wt (CPair.coeff x) + 2/3*(Yout x ^ 2 + Vout x ^ 2) +
      (1/6)*vectorError x + (5/3)*yangDeficit (shrink x) ≤
      3*(‖shrink x‖^2)^2 + (40/9)*mass first x 0 * mass first x 4 := by
  have e : Yout (shrink x) = Yout x := by simp only [Yout,yn,shrink_coeff]
  have v : Vout (shrink x) = Vout x := by simp only [Vout,vn,shrink_coeff]
  rw [yangDeficit,FourCut.split,FourCut.split,e,v,vectorError,M,M]
  linarith only [weighted_error (TopMap16.top x) (TopMap16.top (shrink x)),shrink_loss x hx]

theorem defect_cap (x : Space) (hx : grade 4 x) :
    CPair.wt (CPair.coeff x) + (1/10)*vectorError x + yangDeficit (shrink x) ≤
      (9/5)*(‖x‖^2 - 8/9*mass first x 0)^2 + (8/3)*mass first x 0 * mass first x 4 +
      (6*‖x‖^2-occupation x)^2/30 := by
  have d := defect_balance x hx
  rw [shrink_norm] at d
  linarith only [d, FourCut.split x,m_bound x hx]

end Orbit89
#check Orbit89.spread_sum
#print axioms Orbit89.spread_sum
#check Orbit89.yang_stability
#print axioms Orbit89.yang_stability
#check Orbit89.yang_nonneg
#print axioms Orbit89.yang_nonneg
#check Orbit89.weighted_error
#print axioms Orbit89.weighted_error
#check Orbit89.defect_balance
#print axioms Orbit89.defect_balance
#check Orbit89.defect_cap
#print axioms Orbit89.defect_cap
