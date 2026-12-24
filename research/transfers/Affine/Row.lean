import Affine.Scale

noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem level2 (w : Form) {x : Space} {n : ℕ} (hx : grade (n+2) x) :
    grade n (kill w x) := by
  intro s ne
  have t (i j : Orb) := down (down hx i) j s ne
  simp only [kill,dns,PiLp.smul_apply,eval_sum,t,smul_zero,Finset.sum_const_zero]

def gap (w : Form) (x : Space) (r : ℝ) (i : Orb) :=
  ‖(r:ℂ) • dn w i x + put i (kill w x)‖^2

theorem gap_eq (w : Form) (x : Space) (r : ℝ) (i : Orb) :
    gap w x r i = r^2*‖dn w i x‖^2 + ‖put i (kill w x)‖^2 -
      2*r*(⟪dn w i (take i x),kill w x⟫_ℂ).re := by
  have de : dn w i (take i x) = -take i (dn w i x) := by
    simpa only [dn,lower,axis,EuclideanSpace.single_apply,
      ite_smul,apply_ite, map_one,map_zero,zero_smul,one_smul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,LinearMap.sum_apply,LinearMap.smul_apply]
      using skew_lower (row w i) (axis i) x
  rw [gap,norm_add_sq (𝕜:=ℂ),de,inner_neg_left,← right,inner_smul_left,norm_smul,
    mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.conj_ofReal]
  simp
  ring

theorem gap_sum (w : Form) {x : Space} {n : ℕ} (hx : grade (n+2) x) (r : ℝ) :
    ∑ i, gap w x r i = r^2*(∑ i, ‖dn w i x‖^2) + (10-n-4*r)*‖kill w x‖^2 := by
  let y := kill w x
  have b := trace_take y (level2 w hx)
  have p : ∑ i, ‖put i y‖^2 = (10-(n:ℝ))*‖y‖^2 := by
    simp only [putnorm,occ,sum_sub_distrib,b,sum_const,card_univ,nsmul_eq_mul]
    norm_num [Orb];ring
  have yy : (⟪∑ j, dn w j (take j x),y⟫_ℂ).re = 2*‖y‖^2 := by
    have e : (∑ j, dn w j (take j x)) = (2:ℂ) • y := by unfold y kill; module
    rw [e,inner_smul_left,inner_self_eq_norm_sq_to_K]
    change (conj (2:ℂ) * (‖y‖:ℂ)^2).re = _
    rw [map_ofNat,← Complex.ofReal_pow]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [gap_eq,sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_inner]
  rw [p,yy]
  unfold y;ring

theorem missing_gap (w : Form) {x : Space} {i : Orb} (e : take i x = 0) :
    ‖kill w x‖^2 ≤ gap w x 4 i := by
  have a : take i (kill w x) = 0 := by
    have h (j k : Orb) : take i (take k (take j x)) = 0 := by
      rw [take_take i k,take_take i j,e,map_zero,neg_zero,map_zero,neg_zero]
    simp [kill,dns,map_sum,h]
  rw [gap_eq,e,map_zero,inner_zero_left,Complex.zero_re,putnorm,occ,a,norm_zero]
  linarith only [sq_nonneg ‖dn w i x‖]

theorem two_missing {w : Form} (hw : Alt w) {x : Space} (hx : grade 3 x) {i j : Orb}
    (ne : i ≠ j) (hi : take i x = 0) (hj : take j x = 0) :
    ‖make w x‖^2 ≤ 23/16*wt w*‖x‖^2 := by
  have s := sum_le_univ_sum_of_nonneg (s:={i,j}) (f:=gap w x 4)
    (fun k => sq_nonneg _)
  rw [sum_insert (by simpa using ne : i ∉ ({j} : Finset Orb)),sum_singleton,gap_sum _ hx] at s
  norm_num at s
  have b : ‖kill w x‖^2 ≤ wt w * ‖x‖^2 := by
    let y := kill w x
    have a : ‖make w y‖^2 ≤ wt w * ‖y‖^2 := by
      have e := commute_energy hw y
      rw [twice _ (down2 w hx),norm_zero] at e
      linarith only [e,sum_nonneg (s:=univ) fun k _ => sq_nonneg ‖dn w k y‖]
    change ‖y‖^2 ≤ _
    rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
    · rw [← h];unfold wt;positivity
    have c := norm_inner_le_norm (𝕜:=ℂ) (make w y) x
    rw [dual,show kill w x = y from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,sq_abs] at c
    have d := pow_le_pow_left₀ (sq_nonneg _) c 2
    rw [mul_pow] at d
    apply le_of_mul_le_mul_left _ h
    linarith only [d,mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖)]
  linarith only [missing_gap w hi,missing_gap w hj,s,b,commute_energy hw x]
end CPair
