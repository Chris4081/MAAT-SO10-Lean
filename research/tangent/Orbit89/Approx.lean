import Orbit89.Base

/- Quantitative approach to the square of a skew two-form.
   Commutator estimates at degrees four and two give a scalar inequality.
   The vector error and the shortfall of the square norm enter together. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 CPair
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem vacuum_norm : ‖vac‖ = 1 := by
  simp [vac,mono]

theorem vacuum_grade : grade 0 vac := by
  intro s ne
  simp [vac,mono_at,show s ≠ ∅ from fun e => ne (by rw [e];rfl)]

theorem kill_two {w : Form} (hw : Alt w) {y : Space} (gy : grade 2 y) :
    ‖kill w y‖^2 ≤ wt w * ‖y‖^2 := by
  rcases (sq_nonneg ‖kill w y‖).eq_or_lt with h|h
  · rw [← h]
    unfold wt
    positivity
  apply le_of_mul_le_mul_left _ h
  have e := no_pair hw (level2 w gy)
  linarith only [raise_cs w y,mul_le_mul_of_nonneg_right e (sq_nonneg ‖y‖)]

theorem raise_two {w : Form} (hw : Alt w) {y : Space} (gy : grade 2 y) :
    ‖make w y‖^2 ≤ wt w*‖y‖^2 + (3/5)*‖kill w y‖^2 := by
  have g2 := gap_sum w gy 5
  have n2 : 0 ≤ ∑ i, gap w y 5 i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  norm_num at g2
  linarith only [commute_energy hw y,g2,n2]

theorem square_norm {w : Form} (hw : Alt w) :
    ‖make w (make w vac)‖^2 ≤ 8/5*(wt w)^2 := by
  have gy := YangOrbit.make_grade w vacuum_grade
  have b := no_pair hw vacuum_grade
  rw [vacuum_norm,one_pow,mul_one] at b
  have nonneg : 0 ≤ wt w := by unfold wt; positivity
  linarith only [raise_two hw gy,kill_two hw gy,mul_le_mul_of_nonneg_left b nonneg]

theorem vacuum_projection (w : Form) {x : Space} (hx : grade 4 x) :
    ‖⟪make w (make w vac),x⟫_ℂ‖^2 = ‖kill w (kill w x)‖^2 := by
  rw [dual,dual]
  let z := kill w (kill w x)
  have hz : grade 0 z := level2 w (level2 w hx)
  change ‖⟪vac,z⟫_ℂ‖^2 = ‖z‖^2
  rw [vacuum z hz,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_smul,vacuum_norm]
  simp

theorem approx_scalar {L N Y Z : ℝ} (l : 0 ≤ L)
    (a : 2*L^2 ≤ (2*L*N+Y)*N)
    (b : Y^2 ≤ (L*Y+(3/5)*Z)*N) :
    N*(8/5*L^2*N-Z) ≤ (8/5*L^2)*(55/12)*(9/5*N^2-L) := by
  linarith only [mul_le_mul_of_nonneg_left a l,b,sq_nonneg (Y-8/5*L*N)]

theorem approx_projection {w : Form} (hw : Alt w) {x : Space} (hx : grade 4 x)
    (pairing : DeletionFock16.pair (make w x) x = (wt w : ℂ)) :
    ‖x‖^2*(8/5*(wt w)^2*‖x‖^2-‖⟪make w (make w vac),x⟫_ℂ‖^2) ≤
      (8/5*(wt w)^2)*(55/12)*(9/5*(‖x‖^2)^2-wt w) := by
  have cs := DeletionFock16.pair_bound (make w x) x
  rw [pairing,Complex.norm_real,Real.norm_eq_abs] at cs
  have q := pow_le_pow_left₀ (abs_nonneg _) cs 2
  rw [sq_abs,mul_pow] at q
  have g4 := gap_sum w hx 4
  have n4 : 0 ≤ ∑ i, gap w x 4 i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  norm_num at g4
  have a : 2*‖make w x‖^2 ≤ 2*wt w*‖x‖^2 + ‖kill w x‖^2 := by
    linarith only [commute_energy hw x,g4,n4]
  rw [vacuum_projection w hx]
  apply approx_scalar (Y:=‖kill w x‖^2) (by unfold wt; positivity)
  · linarith only [q,mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖)]
  · exact (raise_cs w x).trans
      (mul_le_mul_of_nonneg_right (raise_two hw (level2 w hx)) (sq_nonneg _))

theorem approx_identity (x b : Space) (K : ℝ) (c : ℂ)
    (e : (K:ℂ)*c = ⟪b,x⟫_ℂ) :
    ‖x - c • b‖^2 + ‖c‖^2 * (K - ‖b‖^2) = ‖x‖^2 - K*‖c‖^2 ∧
    ‖⟪b,x⟫_ℂ‖^2 = K^2*‖c‖^2 := by
  have z : ⟪x,c • b⟫_ℂ = ((K*‖c‖^2 : ℝ) : ℂ) := by
    rw [inner_smul_right,← inner_conj_symm,← e,map_mul,Complex.conj_ofReal,
      mul_left_comm,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  constructor
  · rw [norm_sub_sq (𝕜:=ℂ),z,norm_smul,mul_pow,
      show RCLike.re ((K*‖c‖^2 : ℝ) : ℂ) = K*‖c‖^2 from Complex.ofReal_re _]
    ring
  · rw [← e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem approx_weighted {w : Form} (hw : Alt w) {x : Space} (hx : grade 4 x)
    (pairing : DeletionFock16.pair (make w x) x = (wt w : ℂ)) :
    ∃ c : ℂ, ‖x‖^2 * (‖x - c • make w (make w vac)‖^2 +
      ‖c‖^2 * ((8/5)*(wt w)^2 - ‖make w (make w vac)‖^2)) ≤
      (55/12)*(9/5*(‖x‖^2)^2-wt w) := by
  by_cases zero : wt w = 0
  · refine ⟨0,?_⟩
    rw [zero,zero_smul,sub_zero,norm_zero]
    linarith only [sq_nonneg (‖x‖^2)]
  let K := 8/5*(wt w)^2
  let b := make w (make w vac)
  let c := ⟪b,x⟫_ℂ / (K:ℂ)
  have kp : 0 < K := mul_pos (by norm_num) (sq_pos_of_ne_zero zero)
  have ce : (K:ℂ) * c = ⟪b,x⟫_ℂ := mul_div_cancel₀ _ (by exact_mod_cast kp.ne')
  obtain ⟨a,d⟩ := approx_identity x b K c ce
  have e := approx_projection hw hx pairing
  change ‖x‖^2 * (K*‖x‖^2-‖⟪b,x⟫_ℂ‖^2) ≤ K * _ * _ at e
  rw [d] at e
  refine ⟨c,?_⟩
  rw [a]
  apply le_of_mul_le_mul_left _ kp
  linarith only [e]

theorem approx_square {w : Form} (hw : Alt w) {x : Space} (hx : grade 4 x)
    (pairing : DeletionFock16.pair (make w x) x = (wt w : ℂ)) (hn : 1/9 ≤ ‖x‖^2) :
    ∃ c : ℂ, ‖x - c • make w (make w vac)‖^2 +
      ‖c‖^2 * ((8/5)*(wt w)^2 - ‖make w (make w vac)‖^2) ≤
      (165/4)*(9/5*(‖x‖^2)^2-wt w) := by
  obtain ⟨c,e⟩ := approx_weighted hw hx pairing
  refine ⟨c,?_⟩
  have n := add_nonneg (sq_nonneg ‖x - c • make w (make w vac)‖)
    (mul_nonneg (sq_nonneg ‖c‖) (sub_nonneg.mpr (square_norm hw)))
  linarith only [e,mul_le_mul_of_nonneg_right hn n]

end Orbit89
#check Orbit89.vacuum_norm
#print axioms Orbit89.vacuum_norm
#check Orbit89.vacuum_grade
#print axioms Orbit89.vacuum_grade
#check Orbit89.kill_two
#print axioms Orbit89.kill_two
#check Orbit89.raise_two
#print axioms Orbit89.raise_two
#check Orbit89.square_norm
#print axioms Orbit89.square_norm
#check Orbit89.vacuum_projection
#print axioms Orbit89.vacuum_projection
#check Orbit89.approx_scalar
#print axioms Orbit89.approx_scalar
#check Orbit89.approx_projection
#print axioms Orbit89.approx_projection
#check Orbit89.approx_identity
#print axioms Orbit89.approx_identity
#check Orbit89.approx_weighted
#print axioms Orbit89.approx_weighted
#check Orbit89.approx_square
#print axioms Orbit89.approx_square
