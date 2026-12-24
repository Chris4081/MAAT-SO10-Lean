import BFProj.Axis

/-! The exact loss in the BF projection is the same sum of squared
contractions which bounds the simultaneous BE projection. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Phi16 Cost16 Fields16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def paid (B : Fin 4 → Out) (v : Ext) := ∑ i, ‖lower (B i) v‖^2

theorem BF_paid (B : Fin 4 → Out) (F : Fin 4 → Ext) (v : Ext) :
    ‖⟪v,BF B F⟫_ℂ‖^2 ≤ (∑ i, ‖F i‖^2)*paid B v := by
  rw [← inner_conj_symm (𝕜:=ℂ) v _,RCLike.norm_conj,BF,sum_inner]
  simp_rw [ca]
  have n := (norm_sum_le Finset.univ (fun i => ⟪F i,lower (B i) v⟫_ℂ)).trans
    (Finset.sum_le_sum (fun i _ => norm_inner_le_norm (F i) (lower (B i) v)))
  exact (pow_le_pow_left₀ (norm_nonneg _) n 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

def Cost (a b d e K m r z : ℝ) : Prop :=
  ∃ U R h P Q Y Z : ℝ, e=U+R ∧ 0 ≤ U ∧ 0 ≤ R ∧
    0 ≤ h ∧ h ≤ (1-z)*b ∧
    P^2 ≤ 4*a*U ∧ Q^2 ≤ 4*d*h ∧ Y^2 ≤ 4*(b-h)*U ∧ Z^2 ≤ 4*b*R ∧
    m ≤ P+Q+K ∧ |r| ≤ Y+Z

theorem cost (J B : Fin 4 → Out) (F : Fin 4 → Ext) (v e : Ext) (a : ℂ)
    {m K z : ℝ} (one : ‖v‖=1) (hj : bmass J=1)
    (bound : ∀ y : Out, ‖lower y v‖^2 ≤ (1-z)*‖y‖^2)
    (top : m ≤ 2*‖a‖*‖⟪v,e⟫_ℂ‖+2*‖⟪v,BF B F⟫_ℂ‖+K) :
    Cost (‖a‖^2) (bmass B) (∑ i, ‖F i‖^2) (‖e‖^2) K m (Cost16.r J B e) z := by
  have cap1 : ∀ Y : Ext, ‖phi J B Y‖^2 ≤ bmass B * ‖Y‖^2 := by
    intro Y
    rw [interchange]
    have b := plain B J (part 4 Y)
    have t : ∑ i, ‖create (J i) (part 4 Y)‖^2 ≤ ‖Y‖^2 := by
      have g : ∑ i, ‖create (J i) (part 4 Y)‖^2 ≤
          ∑ i, ‖J i‖^2 * ‖part 4 Y‖^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (Fock16.bound _ _) 2
      rw [← Finset.sum_mul,show ∑ i, ‖J i‖^2 = 1 from hj, one_mul] at g
      exact g.trans (norm_part _ _)
    rw [norm_neg]
    exact b.trans (mul_le_mul_of_nonneg_left t (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨q,qb,qt⟩ := dual_est (phi J B) cap1 v e one
  refine ⟨_,_,paid B v,_,_,2*(‖⟪v,e⟫_ℂ‖*‖phi J B v‖),2*(‖rest v e‖*q),balance v e one,
    sq_nonneg _,sq_nonneg _,Finset.sum_nonneg fun _ _ => sq_nonneg _,?_,?_,?_,?_,?_,top,?_⟩
  · rw [bmass,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bound _
  · exact le_of_eq (by ring)
  · linarith only [BF_paid B F v]
  · have t : ‖phi J B v‖^2 ≤ bmass B - paid B v :=
      le_sub_iff_add_le.mpr (Phi16.both J B v one hj)
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg ‖⟪v,e⟫_ℂ‖)]
  · have t : q^2 ≤ bmass B := by linarith only [qb,sq_nonneg ‖phi J B v‖]
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg ‖rest v e‖)]
  · have sr := (Complex.abs_re_le_norm (phi J B e)).trans qt
    rw [Cost16.r,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [sr]

theorem top (M CC : TopMap16.Target) (E F v : Ext) (a : ℂ)
    (pr : ∀ Y, ‖⟪M,TopMap16.L Y⟫_ℂ‖ ≤ ‖M‖ * ‖⟪v,Y⟫_ℂ‖)
    (h : M = (2*a) • TopMap16.L E + (2:ℂ) • TopMap16.L F + CC) :
    ‖M‖ ≤ 2*‖a‖*‖⟪v,E⟫_ℂ‖+2*‖⟪v,F⟫_ℂ‖+TopMap16.K M CC := by
  rcases (norm_nonneg M).eq_or_lt with z|p
  · rw [← z]; unfold TopMap16.K; positivity
  have h1 : ‖M‖^2 ≤ 2*‖a‖*‖⟪M,TopMap16.L E⟫_ℂ‖ + 2*‖⟪M,TopMap16.L F⟫_ℂ‖ + ‖⟪M,CC⟫_ℂ‖ := by
    have d := congrArg (fun X => ⟪M,X⟫_ℂ) h
    dsimp only at d
    rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right] at d
    have g : ‖M‖^2 = ‖⟪M,M⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow]
      change _ = ‖(‖M‖:ℂ)‖^2
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [g,d]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    apply (norm_add_le _ _).trans
    simp
  have h2 : TopMap16.K M CC * ‖M‖ = ‖⟪M,CC⟫_ℂ‖ := div_mul_cancel₀ _ p.ne'
  apply le_of_mul_le_mul_right _ p
  linarith only [h1,h2,pr F,mul_le_mul_of_nonneg_left (pr E) (norm_nonneg a)]

theorem estimate {X : X10} (hx : grade 4 X) (J : VDrop16.Probe)
    (hj : CF16.mass basis J = 1) (v : Ext) (hv : ‖v‖=1)
    (pr : ∀ Y, ‖⟪TopMap16.top X,TopMap16.L Y⟫_ℂ‖ ≤ ‖TopMap16.top X‖ * ‖⟪v,Y⟫_ℂ‖)
    (z : ℝ) (bound : ∀ y : Out, ‖lower y v‖^2 ≤ (1-z)*‖y‖^2) :
    Cost (mass first X 0) (mass first X 1) (mass first X 3) (mass first X 4)
      (Geom16.K X) ‖TopMap16.top X‖ (VDrop16.r X J) z := by
  have t := top _ _ _ _ _ _ pr (BF16.top_eq hx)
  rw [massA hx,massB hx,Blocks16.mass_F,Blocks16.mass_E,VDrop16.r,BE16.physical hx J]
  unfold CF16.mass
  simp_rw [Blocks16.F_apply]
  exact cost _ _ (BF16.Frow X) v _ _ hv hj bound t

#print axioms BF_paid
#print axioms cost
#print axioms estimate
end BFProj
