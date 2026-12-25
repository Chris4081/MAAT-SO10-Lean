import Orbit89.Stability

/- The odd projection first becomes small by the 0.508 estimate.
   Testing the curve at 1.65 v then puts the entire window in the
   0.57 regime. We keep the linear occupation loss throughout. -/
noncomputable section
namespace Better
open Orbit89 Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 6000000

theorem middle_curve {m v L : ℝ} (data : BFProj.Data m v L)
    (m0 : 0 ≤ m) (v0 : 0 ≤ v) (vb : v ≤ 0.1) (lo : 2.66 ≤ L) (hi : L ≤ 8/3) :
    m^2+0.54*v^2 ≤ (6-L)^2/12 := by
  have rr := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have vs := pow_le_pow_left₀ v0 vb 2
  have w := Dual89.curve (Real.sqrt_pos.mpr (by norm_num)) rr data
    (show 0 ≤ 1.65*v by positivity) (by linarith only [vs])
  have k : Real.sqrt 12*m ≤ 6-L-0.988*v^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right lo (sq_nonneg v),sq_nonneg v]
  have f := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,rr] at f
  linarith only [f,mul_le_mul_of_nonneg_right hi (sq_nonneg v),
    mul_le_mul_of_nonneg_left vs (sq_nonneg v),sq_nonneg v]

theorem middle_balance (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.66 ≤ occupation y)
    (g : slack y ≤ 0.00008) :
    Vout y ^ 2 ≤ (100/7) * slack y ∧ massError y ≤ (4104/91) * slack y := by
  obtain ⟨hl,_,_,w,q,_⟩ := four y hy n
  have sq4 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have vb : Vout y ≤ 0.706 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,sq_nonneg (Yout y),sq4]
  have data := BFProj.coupled y hy n
  have j := joint508 (M y) (Vout y) (occupation y) (by linarith only [lo]) hi
    (norm_nonneg _) (Real.sqrt_nonneg _) vb data
  unfold slack Dual89.cap at g ⊢
  have v1 : Vout y ≤ 0.1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,g,j,w]
  have h := middle_curve data (norm_nonneg _) (Real.sqrt_nonneg _) v1 lo hi
  have v : Vout y ≤ 0.08 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [q,g,h,w]
  have f := tightV data (norm_nonneg _) (Real.sqrt_nonneg _) v lo hi
  have big : 19/6 ≤ Real.sqrt 12*M y := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ M y from norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    linarith only [g,w,q,pow_le_pow_left₀ (show 0 ≤ Vout y from Real.sqrt_nonneg _) v 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6-8/3) (sub_le_sub_left hi 6) 2]
  have b := mass_balance y hy n (by linarith only [lo]) (by linarith only [hi,big])
  constructor <;> linarith only [b,f,w,q]

theorem middle_slack (y : Space) (hi : occupation y ≤ 8/3)
    (lo : 2.66 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y)) :
    27*slack y + 0.85*(8/3-occupation y) ≤ B := by
  have ts := mul_le_mul_of_nonneg_right (sub_le_sub_left lo (8/3)) (sub_nonneg.mpr hi)
  unfold slack Dual89.cap
  linarith only [b,ts,hi]

theorem sector_scalar {a b d e t B : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d) (t0 : 0 ≤ t)
    (masses : e = a-1/3 + (t+b-d)/2)
    (cost : (91/152)*(b+d+1.5*(a-3*e)^2)+0.85*t ≤ B)
    (small : B ≤ 0.002) :
    6*(a-1/2)^2 ≤ 1.5*(a-3*e)^2+0.24*(t+b+d) ∧
    (273/76)*(a-1/2)^2 + 0.44*(b+d) + 0.7*t ≤ B := by
  let h := a-1/2
  let r := a-3*e
  let A := t+b+d
  let T := t+b-d
  have id : 2*h = -r-1.5*T := by unfold r h T;linarith only [masses]
  change (91/152)*(b+d+1.5*r^2)+0.85*t ≤ B at cost
  have rr : r^2 ≤ 0.05^2 := by linarith only [cost,b0,d0,t0,small]
  have rh : r ≤ 0.05 := le_of_sq_le_sq rr (by norm_num)
  have rl : -r ≤ 0.05 := le_of_sq_le_sq (by rw [neg_sq];exact rr) (by norm_num)
  have cap : A ≤ 0.004 := by unfold A;linarith only [cost,small,sq_nonneg r,t0]
  have rt : r*T ≤ 0.05*A := by
    unfold A T
    linarith only [mul_le_mul_of_nonneg_right rh (add_nonneg t0 b0),
      mul_le_mul_of_nonneg_right rl d0]
  have tt : T^2 ≤ 0.004*A := by
    have ap : 0 ≤ A := by unfold A;positivity
    have sq := mul_le_mul_of_nonneg_right cap ap
    unfold A T at *
    linarith only [sq,mul_nonneg (add_nonneg t0 b0) d0]
  have id2 := congrArg (fun z : ℝ => z^2) id
  have bound : 6*h^2 ≤ 1.5*r^2+0.24*A := by
    change (2*h)^2 = (-r-1.5*T)^2 at id2
    have ap : 0 ≤ A := by unfold A;positivity
    linarith only [rt,tt,id2,ap]
  refine ⟨bound,?_⟩
  unfold A h r at bound
  unfold r at cost
  linarith only [bound,cost,b0,d0,t0]

theorem frame_charge (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.66 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.002) :
    (273/76)*(mass first y 0-1/2)^2 +
      0.44*(mass first y 1 + mass first y 3) + 0.7*(8/3-occupation y) ≤ B := by
  have g := middle_slack y hi lo b
  have f := (middle_balance y hy n hi lo (by linarith only [g,hi,small])).2
  have bal : mass first y 4 = mass first y 0-1/3+
      (8/3-occupation y+mass first y 1-mass first y 3)/2 := by
    linarith only [n,total_mass first y,(four y hy n).2.2.1]
  unfold massError at f
  exact (sector_scalar (nonneg y 1) (nonneg y 3) (sub_nonneg.mpr hi) bal
    (by linarith only [g,f]) small).2

theorem frame_sharp (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (hi : occupation y ≤ 8/3) (lo : 2.66 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.002) :
    0.4763 ≤ mass first y 0 ∧ 0.5344 ≤ ‖shrink y‖^2 ∧
      (B ≤ 0.00125 → 0.4813 ≤ mass first y 0 ∧ 0.5389 ≤ ‖shrink y‖^2) := by
  have cost := frame_charge y hy n hi lo b small
  have sq : (mass first y 0-1/2)^2 ≤ (76/273) * B := by
    linarith only [cost,nonneg y 1,nonneg y 3,hi]
  have helper (r : ℝ) (hr : 0 ≤ r) (cap : (76/273)*B ≤ r^2) :
      1/2-r ≤ mass first y 0 ∧ 1-(8/9)*(1/2+r) ≤ ‖shrink y‖^2 := by
    have low : -(mass first y 0 - 1/2) ≤ r :=
      le_of_sq_le_sq (by rw [neg_sq];exact sq.trans cap) hr
    have up := le_of_sq_le_sq (sq.trans cap) hr
    rw [shrink_norm,n]
    constructor <;> linarith only [low,up]
  obtain ⟨hl,hu⟩ := helper 0.0237 (by norm_num) (by linarith only [small])
  refine ⟨by linarith only [hl],by linarith only [hu],?_⟩
  intro tiny
  obtain ⟨tl,tu⟩ := helper 0.0187 (by norm_num) (by linarith only [tiny])
  exact ⟨by linarith only [tl],by linarith only [tu]⟩

theorem frame_masses (y : Space) (hy : grade 4 y) (n : ‖y‖^2 = 1)
    (_tr : (∑ i, CPair.occ y i ^ 2) = 56/27) (hi : occupation y ≤ 8/3)
    (lo : 2.66 ≤ occupation y) {B : ℝ}
    (b : B = 27*(31/27-CPair.wt (CPair.coeff y))+(224/9)*(8/3-occupation y))
    (small : B ≤ 0.002) :
    0.4 ≤ mass first y 0 ∧ (B ≤ 0.00125 → 0.4735 ≤ mass first y 0 ∧ 0.532 ≤ ‖shrink y‖^2) := by
  obtain ⟨m,_,f⟩ := frame_sharp y hy n hi lo b small
  refine ⟨by linarith only [m],?_⟩
  intro tiny
  obtain ⟨mt,nt⟩ := f tiny
  exact ⟨by linarith only [mt],by linarith only [nt]⟩

end Better
#check Better.middle_curve
#print axioms Better.middle_curve
#check Better.middle_balance
#print axioms Better.middle_balance
#check Better.middle_slack
#print axioms Better.middle_slack
#check Better.sector_scalar
#print axioms Better.sector_scalar
#check Better.frame_charge
#print axioms Better.frame_charge
#check Better.frame_sharp
#print axioms Better.frame_sharp
#check Better.frame_masses
#print axioms Better.frame_masses
