import Affine.Pair

noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem down {n : ℕ} {x : Space} (hx : grade (n+1) x) (i : Orb) :
    grade n (take i x) := by
  intro s ne
  rw [take_at]
  split
  · rfl
  · rename_i h
    rw [hx _ (by rw [Finset.card_insert_of_notMem h];omega),mul_zero]

theorem down2 (w : Form) {x : Space} (hx : grade 3 x) : grade 1 (kill w x) := by
  intro s ne
  have t (i j : Orb) := down (down hx i) j s ne
  simp only [kill,dns,PiLp.smul_apply,eval_sum,t,smul_zero,Finset.sum_const_zero]

theorem twice (w : Form) {x : Space} (hx : grade 1 x) : kill w x = 0 := by
  have t (i j : Orb) : take j (take i x) = 0 := by
    ext s : 1
    rw [take_at]
    split
    · rfl
    · rename_i h
      rw [down hx i _ (by rw [Finset.card_insert_of_notMem h];omega),mul_zero];rfl
  simp [kill,dns,t]

theorem cost (w : Form) {x : Space} (hx : grade 3 x) {i : Orb} (hi : take i x = 0) :
    ‖kill w x‖^2 ≤ 2 * ∑ j, ‖dn w j x‖^2 := by
  let y := kill w x
  have b : (∑ j, ‖take j y‖^2) = ‖y‖^2 := by simpa using trace_take y (down2 w hx)
  have p (j : Orb) (z : Space) : ‖put j z‖^2+‖take j z‖^2=‖z‖^2 := by
    have a := pyth (axis j) z
    rw [create_axis] at a
    simpa [lower,axis,EuclideanSpace.single_apply,ite_smul] using a
  have u := Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => p j y
  rw [Finset.sum_add_distrib,b,Finset.sum_const,Finset.card_univ,
    show Fintype.card Orb = 10 from rfl,nsmul_eq_mul] at u
  have ty : take i y = 0 := by
    have e (j k : Orb) : take i (take k (take j x)) = 0 := by
      rw [take_take i k,take_take i j,hi,map_zero,neg_zero,map_zero,neg_zero]
    simp [y,kill,dns,map_sum,e]
  have z : ‖put i y‖^2 = ‖y‖^2 := by simpa [ty] using p i y
  have r (j : Orb) : 8*(⟪dn w j (take j x),y⟫_ℂ).re ≤
      16*‖dn w j x‖^2+‖put j y‖^2-(if j=i then ‖y‖^2 else 0) := by
    by_cases h : j=i
    · subst j
      simp only [hi,map_zero,inner_zero_left,Complex.zero_re,z,if_true]
      linarith only [sq_nonneg ‖dn w i x‖]
    have de : dn w j (take j x) = -take j (dn w j x) := by
      simpa only [create_axis,dn,lower,axis,EuclideanSpace.single_apply,
        ite_smul,apply_ite, map_one,map_zero,zero_smul,one_smul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,LinearMap.sum_apply,LinearMap.smul_apply]
        using skew_lower (row w j) (axis j) x
    rw [if_neg h,de,inner_neg_left,← right]
    have a := (Complex.re_le_norm (-⟪dn w j x,put j y⟫_ℂ)).trans
      ((norm_neg _).le.trans (norm_inner_le_norm _ _))
    linarith only [a,sq_nonneg (4*‖dn w j x‖-‖put j y‖)]
  have t := Finset.sum_le_sum (s:=Finset.univ) fun j _ => r j
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ i),← Complex.re_sum,← sum_inner] at t
  have yy : (⟪∑ j, dn w j (take j x),y⟫_ℂ).re = 2*‖y‖^2 := by
    have e : (∑ j, dn w j (take j x)) = (2:ℂ) • y := by unfold y kill; module
    rw [e,inner_smul_left,inner_self_eq_norm_sq_to_K]
    change (conj (2:ℂ) * (‖y‖:ℂ)^2).re = _
    rw [map_ofNat,← Complex.ofReal_pow]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [yy] at t
  change ‖y‖^2 ≤ _
  norm_num at u
  linarith only [u,t]

theorem sharp {w : Form} (hw : Alt w) {x : Space} (hx : grade 3 x) {i : Orb}
    (hi : take i x = 0) : ‖make w x‖^2 ≤ 3/2*wt w*‖x‖^2 := by
  let y := kill w x
  have a : ‖make w y‖^2 ≤ wt w * ‖y‖^2 := by
    have e := commute_energy hw y
    rw [twice _ (down2 w hx),norm_zero] at e
    linarith only [e,Finset.sum_nonneg (s:=Finset.univ) fun j _ => sq_nonneg ‖dn w j y‖]
  have k : ‖y‖^2 ≤ wt w * ‖x‖^2 := by
    rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
    · rw [← h];unfold wt;positivity
    have c := norm_inner_le_norm (𝕜:=ℂ) (make w y) x
    rw [dual,show kill w x = y from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,sq_abs] at c
    have d := pow_le_pow_left₀ (sq_nonneg _) c 2
    rw [mul_pow] at d
    apply le_of_mul_le_mul_left _ h
    linarith only [d,mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖)]
  unfold y at k
  linarith only [k,cost w hx hi,commute_energy hw x]

#print axioms sharp
end CPair
