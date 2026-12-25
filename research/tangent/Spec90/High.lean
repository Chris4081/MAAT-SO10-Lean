import Range91.Threshold

/-! A longer negative rescaling at a highly occupied axis. -/
noncomputable section
namespace Spec90
open CPair Fock16 Purity16 Paper16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6200000

def High (W t : ℝ) : Prop :=
  ∃ R P c G : ℝ, W-R ≤ 4*(1-t)*(t+G) ∧ 6*G^2 ≤ 4*t^2-P ∧
    2*c ≤ P + 56/27 - 16*(1-t)^2/9 ∧
    4*(0.32*W+0.68*R) ≤ 3*(52/27-0.68*(8*t-2*c)+0.4624*(4*t^2-P))

theorem high068_of_defect (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hd : ProductDefect (test x i) (take i x)) :
    Spec90.High (wt (coeff x)) (occ x i) := by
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
  have sc := rescale x hx n i (-0.68) (by norm_num)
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

theorem high068 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27) (i : Orb) :
    Spec90.High (wt (coeff x)) (occ x i) := by
  apply high068_of_defect x hx unit tr s i
  apply product_defect (alt_test x i) (down hx i) (i:=i)
  · ext t : 1
    simp [take_at]
  · intro j
    simp [test]


theorem ceiling (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 32/27 ≤ wt (coeff x)) : occ x i ≤ 0.74163 := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := high068 x hx unit tr s i
  have hi : occ x i ≤ 1 := by linarith only [putnorm x i,unit,sq_nonneg ‖put i x‖]
  by_contra! big
  linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-25*(1-occ x i)/18),
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr big.le)]

#print axioms ceiling
end Spec90
