import Global.Axis
import Affine.Row

/- Link the high-occupation test to the exact three-form defect at the
   single test form dictated by the input. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1250000

theorem upper_cut_slope (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/25 ≤ wt (coeff x)) (limit : moment x i ≤ 2.557 * occ x i ^ 2 + 8.5 * (occ x i - 0.7051)) :
    occ x i < 0.7051 := by
  by_contra! h
  have a := rescale x hx n i (-0.55) (by norm_num)
  rw [show D x = 52/27 by rw [D,n,s];norm_num] at a
  have b := incident x hx i
  rw [n] at b
  unfold remW at a
  linarith only [h,hw,a,b,limit,center_cs x hx tr s i 0.86,sq_nonneg (occ x i-0.7051)]

theorem upper_cut (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/25 ≤ wt (coeff x)) (limit : moment x i ≤ 2.557 * occ x i ^ 2) :
    occ x i < 0.7051 := by
  by_contra! h
  exact (not_lt.mpr h) (upper_cut_slope x hx n tr s i hw (by linarith only [limit,h]))

theorem joint_lower (x : Space) (i j : Orb) (ne : i ≠ j) :
    occ (take i x) j = joint x i j := by
  have q : take j (take i x) = -take i (take j x) := take_take _ _ _
  have g : ‖put i (take i (take j x))‖^2 = occ (take j x) i := by
    have e : take i (take i (take j x)) = 0 := by
      ext s : 1
      simp [take_at]
    rw [putnorm,occ,e,norm_zero,occ];ring
  have t : occ (put i (take i x)) j = joint x i j := by
    rw [occ_sum,joint]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : i ∈ s <;> simp [h,put_take_at]
  rw [occ,car',if_neg ne.symm,zero_sub,norm_neg,take_take j i,map_neg,norm_neg,g] at t
  rw [occ,q,norm_neg]
  exact t

theorem moment_lower (x : Space) (i : Orb) :
    moment x i = occ x i ^ 2 + ∑ j, occ (take i x) j ^ 2 := by
  rw [moment,show occ x i ^ 2 = ∑ j : Orb, if i=j then occ x i ^ 2 else 0 by simp,
    ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    have q : take i (take i x) = 0 := by ext s : 1;simp [take_at]
    have t : joint x i i = occ x i := by simp [joint,occ_sum]
    simp [q,t,occ]
  simp [e,joint_lower x i j e]

def delta3 (z : Space) := 3 * (‖z‖^2)^2 - ∑ j, occ z j ^ 2

def excess (w : Form) (z : Space) := ‖kill w z‖^2 - ∑ j, ‖dn w j z‖^2

/-- Sufficient local estimate. It is only invoked on a single test two-form
    and a single contraction of the given state. -/
def ProductDefect (w : Form) (z : Space) : Prop :=
  6 * (max 0 (excess w z))^2 ≤ (wt w)^2 * delta3 z

theorem delta3_nn (z : Space) (hz : grade 3 z) : 0 ≤ delta3 z := by
  have b := sum_nonneg (s:=univ) (f:=fun i => occ z i * ‖put i z‖^2)
    fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  simp only [putnorm,mul_sub,←pow_two,sum_sub_distrib,←sum_mul,occ,trace_take z hz] at b
  unfold delta3 occ
  norm_num at b
  linarith only [b]

theorem high_of_defect (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hd : ProductDefect (test x i) (take i x)) :
    DoubleStep.High (wt (coeff x)) (occ x i) := by
  let z := take i x
  let w := test x i
  let G := Real.sqrt (delta3 z / 6)
  have gs : G^2 = delta3 z / 6 := Real.sq_sqrt (div_nonneg (delta3_nn _ (down hx i)) (by norm_num))
  have a : 0 ≤ inc x i := by
    unfold inc wt
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have q : ‖make w z‖^2 ≤ inc x i*(occ x i+G) := by
    have d : 6 * (max 0 (excess w z))^2 ≤ (inc x i)^2 * delta3 z := hd
    have k : max 0 (excess w z) ≤ inc x i * G := by
      apply le_of_sq_le_sq _ (mul_nonneg a (Real.sqrt_nonneg _))
      rw [mul_pow,gs]
      linarith only [d]
    have r : ‖make w z‖^2 = excess w z + inc x i * occ x i := by
      have g := commute_energy (alt_test x i) z
      unfold excess
      change ‖make w z‖^2 + (∑ j, ‖dn w j z‖^2) = ‖kill w z‖^2 + inc x i * occ x i at g
      linarith only [g]
    linarith only [r,(le_max_right 0 (excess w z)).trans k]
  have sc := rescale x hx n i (-0.6) (by norm_num)
  rw [show D x = 52/27 by rw [D,n,s];norm_num] at sc
  refine ⟨remW x i,moment x i,corr x i,G,?_,?_,?_,by linarith only [sc]⟩
  · have pn : 1-occ x i = ‖put i x‖^2 := by rw [putnorm,n]
    rw [pn,remW,sub_sub_cancel]
    rcases a.eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    apply le_of_mul_le_mul_left _ h
    have b := congrArg (fun u : ℂ => ‖u‖) (dual_value x i)
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg a] at b
    have c := pow_le_pow_left₀ (norm_nonneg _) (DeletionFock16.pair_bound (make w z) (put i x)) 2
    rw [mul_pow] at c
    change 2 * ‖DeletionFock16.pair (make w z) (put i x)‖ = inc x i at b
    linarith only [congrArg (fun u : ℝ => u^2) b,c,mul_le_mul_of_nonneg_right q (sq_nonneg ‖put i x‖)]
  · rw [gs,moment_lower]
    unfold delta3 z occ
    exact le_of_eq (by ring)
  · linarith only [center_cs x hx tr s i 1]

theorem high_spread (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (spread : moment x i ≤ 5/2 * occ x i ^ 2) :
    DoubleStep.High (wt (coeff x)) (occ x i) := by
  have sc := rescale x hx n i (-0.6) (by norm_num)
  rw [show D x = 52/27 by rw [D,n,s];norm_num] at sc
  have b := incident x hx i
  rw [n] at b
  refine ⟨remW x i,moment x i,corr x i,occ x i/2,?_,?_,?_,by linarith only [sc]⟩
  · unfold remW
    linarith only [b]
  · linarith only [spread]
  · linarith only [center_cs x hx tr s i 1]

open DeletionFock16 in
theorem remainder_sq (x : Space) (i : Orb) : remW x i ≤ (‖x‖^2-occ x i)^2 := by
    have h : Alt (coeff (dil x i 0)) := fun j k => pair_neg10 _ _
    have a := star_energy h (absent (removed x i))
    rw [dil_W] at a
    have e : row (coeff (dil x i 0)) i = -DeletionFock16.sq x (axis i) := by
      ext k
      change coeff (dil x i 0) i k = -DeletionFock16.sq x (axis i) k
      rw [dil_coeff,if_pos (Or.inl rfl),sq_apply,create_axis]
      exact pair_neg10 _ _
    rw [e,norm_neg] at a
    have b := pow_le_pow_left₀ (norm_nonneg _)
      (square_estimate x (axis i) (by simp [axis])) 2
    rw [create_axis,putnorm] at b
    unfold remW
    linarith only [a,b]

theorem upper_of_defect (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/25 ≤ wt (coeff x)) (hd : ProductDefect (test x i) (take i x)) :
    occ x i < 0.7051 := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := high_of_defect x hx n tr s i hd
  by_contra! h
  linarith only [h,hw,prod,gain,cs,scaled,sq_nonneg (G-10*(1-occ x i)/9),
    sq_nonneg (occ x i-0.7051)]

/-- Every putative failure of the upper occupation cutoff must pass both
    a concentration and a near-saturation test on actual contractions. -/
theorem high_candidate (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/25 ≤ wt (coeff x)) (ht : 0.7051 ≤ occ x i) :
    ¬ ProductDefect (test x i) (take i x) ∧
    2.557 * occ x i ^ 2 + 8.5 * (occ x i - 0.7051) < moment x i ∧
    0.8687 * inc x i * occ x i < ‖kill (test x i) (take i x)‖^2 := by
  refine ⟨fun hd => (not_lt.mpr ht) (upper_of_defect x hx n tr s i hw hd),
    lt_of_not_ge (fun p => (not_lt.mpr ht) (upper_cut_slope x hx n tr s i hw p)),?_⟩
  by_contra! h
  have t : take i (take i x) = 0 := by ext u : 1;simp [take_at]
  have costw := cost (test x i) (down hx i) t
  have e := commute_energy (alt_test x i) (take i x)
  change _ = _ + inc x i * occ x i at e
  have q : ‖make (test x i) (take i x)‖^2 ≤ 1.43435 * inc x i * occ x i := by
    linarith only [h,costw,e]
  have rem := remainder_sq x i
  rw [n] at rem
  unfold remW at rem
  have a : 0 < inc x i := by
    have pt := putnorm x i
    rw [n] at pt
    linarith only [hw,ht,rem,mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 1-occ x i by rw [← pt];exact sq_nonneg _)]
  have b := congrArg (fun u : ℂ => ‖u‖) (dual_value x i)
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg a.le] at b
  have c := pow_le_pow_left₀ (norm_nonneg _)
    (DeletionFock16.pair_bound (make (test x i) (take i x)) (put i x)) 2
  rw [mul_pow] at c
  have d : inc x i ≤ 5.7374 * occ x i * ‖put i x‖^2 := by
    apply le_of_mul_le_mul_left _ a
    linarith only [congrArg (fun u : ℝ => u^2) b,c,mul_le_mul_of_nonneg_right q (sq_nonneg ‖put i x‖)]
  rw [putnorm,n] at d
  linarith only [rem,hw,ht,d,sq_nonneg (occ x i-0.7051)]

#print axioms upper_cut_slope
#print axioms upper_cut
#print axioms high_of_defect
#print axioms high_spread
#print axioms upper_of_defect
#print axioms high_candidate
end CPair
