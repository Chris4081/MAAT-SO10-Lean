import Affine.Row

/- Pairing saturation forces two successive raising steps. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem pcs (w : Form) (z : ℂ) (x : Space) : make w (z • x) = z • make w x := by
  simp only [make,map_smul,← Finset.smul_sum,smul_comm (2:ℂ)⁻¹ z]

theorem vacuum (z : Space) (hz : grade 0 z) : z = z ∅ • vac := by
  ext s : 1
  simp only [PiLp.smul_apply,smul_eq_mul,vac,mono_at]
  by_cases h : s=∅
  · subst s;simp
  rw [if_neg h,hz _ (by simpa using h),mul_zero]

theorem take0 {z : Space} (hz : grade 0 z) (i : Orb) : take i z = 0 := by
  ext s : 1
  rw [take_at]
  split
  · rfl
  · rename_i h
    rw [hz _ (by rw [card_insert_of_notMem h];omega),mul_zero];rfl

theorem no_pair {w : Form} (hw : Alt w) {z : Space} (hz : grade 0 z) :
    ‖make w z‖^2 ≤ wt w*‖z‖^2 := by
  have a := commute_energy hw z
  have e : kill w z = 0 := by simp [kill,take0 hz]
  rw [e,norm_zero] at a
  linarith only [a,sum_nonneg (s:=univ) fun j _ => sq_nonneg ‖dn w j z‖]

theorem raise_cs (w : Form) (x : Space) :
    (‖kill w x‖^2)^2 ≤ ‖make w (kill w x)‖^2 * ‖x‖^2 := by
  have c := norm_inner_le_norm (𝕜:=ℂ) (make w (kill w x)) x
  rw [dual,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,sq_abs] at c
  simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) c 2

theorem tight (w : Form) (x : Space) (r : ℝ)
    (a : ‖kill w x‖^2 = r*‖x‖^2) (b : ‖make w (kill w x)‖^2 ≤ r * ‖kill w x‖^2) :
    make w (kill w x) = (r:ℂ) • x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,dual,inner_self_eq_norm_sq_to_K,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change ‖make w (kill w x)‖^2 - 2*((r:ℂ) * (‖kill w x‖:ℂ)^2).re + r^2*‖x‖^2 = 0
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have low := sq_nonneg ‖make w (kill w x) - (r:ℂ) • x‖
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,dual,inner_self_eq_norm_sq_to_K,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at low
  change 0 ≤ ‖make w (kill w x)‖^2 - 2*((r:ℂ) * (‖kill w x‖:ℂ)^2).re + r^2*‖x‖^2 at low
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at low
  linarith only [b,low,congrArg (fun s : ℝ => r*s) a]

theorem align {w : Form} (hw : Alt w) (nw : wt w = 9/5)
    {x : Space} (hx : grade 4 x) (nx : ‖x‖^2 = 1) (big : (9/5)^2 ≤ ‖make w x‖^2) :
    ∃ (y z : Space), grade 2 y ∧ grade 0 z ∧ ‖z‖^2 = 648/125 ∧
      make w y = (72/25:ℂ) • x ∧ make w z = (9/5:ℂ) • y ∧ kill w y = z ∧
      ∀ i, (5:ℂ) • dn w i y + put i z = 0 := by
  let y := kill w x
  let z := kill w y
  have gy : grade 2 y := level2 w hx
  have gz : grade 0 z := level2 w gy
  have up4 := commute_energy hw x
  have up2 := commute_energy hw y
  rw [nw,nx] at up4
  rw [nw] at up2
  have g4 := gap_sum w hx 4
  have g2 := gap_sum w gy 5
  have n4 : 0 ≤ ∑ i, gap w x 4 i := sum_nonneg (fun _ _ => sq_nonneg _)
  have n2 : 0 ≤ ∑ i, gap w y 5 i := sum_nonneg (fun _ _ => sq_nonneg _)
  norm_num at g4 g2
  have k : ‖z‖^2 ≤ 9/5 * ‖y‖^2 := by
    rcases (sq_nonneg ‖z‖).eq_or_lt with h|h
    · rw [← h];positivity
    apply le_of_mul_le_mul_left _ h
    have e := no_pair hw gz
    rw [nw] at e
    linarith only [show (‖z‖^2)^2 ≤ ‖make w z‖^2 * ‖y‖^2 from raise_cs w y,
      mul_le_mul_of_nonneg_right e (sq_nonneg ‖y‖)]
  have l : 72/25 ≤ ‖y‖^2 := by linarith only [n4,g4,big,up4]
  have u : ‖make w y‖^2 ≤ 72/25 * ‖y‖^2 := by linarith only [up2,g2,n2,k]
  have s := raise_cs w x
  rw [nx,mul_one] at s
  change (‖y‖^2)^2 ≤ ‖make w y‖^2 at s
  have ny : ‖y‖^2 = 72/25 := by nlinarith only [s,u,l]
  rw [ny] at s
  have e : ‖z‖^2 = 648/125 := by linarith only [k,ny,up2,s,g2,n2]
  have a := tight w x (72/25) (by rw [nx,mul_one];exact ny) u
  have b := tight w y (9/5) (by rw [ny,show kill w y = z from rfl,e];norm_num)
    (by rw [← nw];exact no_pair hw gz)
  push_cast at a b
  refine ⟨y,z,gy,gz,e,a,b,rfl,fun i => ?_⟩
  have si := single_le_sum (f:=gap w y 5) (fun j _ => sq_nonneg _) (mem_univ i)
  have zero : gap w y 5 i = 0 := by linarith only [si,g2,e,up2,ny,s,show 0 ≤ gap w y 5 i from sq_nonneg _]
  unfold gap at zero
  push_cast at zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp zero)
end CPair
