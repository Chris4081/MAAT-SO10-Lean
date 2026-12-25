import CloudGap
import EverySplit

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- Use the affine inequality before the small cutoff. -/
theorem envelope (x : Input) : W x ≤ 9/5 * N x ^ 2 := by
  rcases (show 0 ≤ N x from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with z|p
  · have h := (W_safe.2 x).2
    rw [← z] at h ⊢
    linarith
  let r := (Real.sqrt (N x))⁻¹
  have m : r^2*N x = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have k : r^4*N x^2 = 1 := by rw [show r^4=(r^2)^2 by ring,← mul_pow,m];ring
  let y := (r:ℂ) • x
  obtain ⟨nm,_,ww⟩ := scaling x r
  have n : N y = 1 := nm.trans m
  have lo := (Connect.norm_range y n).1
  rw [S_purity] at lo
  have a := CPair.affine y n
  have e : W y = 2-32*P₁ y+36*P₂ y := Paper16.identity y n
  apply le_of_mul_le_mul_left _ (show 0 < r^4 by unfold r; positivity)
  linarith only [lo,a,e,ww,k]

theorem cut27 (z u : Input) (nz : N z ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line z u t) ≤ 1+t^2) :
    W (line z u (1/27)) ≤ W z + 4/27 := by
  have hs : SafeQuart (fun a => (20/9)*W a) := by
    refine ⟨?_,fun a => ⟨mul_nonneg (by norm_num) (W_safe.2 a).1,by linarith only [envelope a]⟩⟩
    intro x v
    obtain ⟨l,q,c,e⟩ := w_quart x v
    dsimp only at e
    exact ⟨20/9*l,20/9*q,20/9*c,fun t => by dsimp only; rw [e]; ring⟩
  obtain ⟨l,q,c,e,hl,hq,hc⟩ := BasisF.Cloud.coeff_bounds _ hs z u nz nu norm
  have b : W u ≤ 9/5 := by
    have d : 0 ≤ N u := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [envelope u,nu,d]
  linarith only [e (1/27),b,(abs_le.mp hl).2,(abs_le.mp hq).2,(abs_le.mp hc).2]

abbrev Mask := Fin 210 → Prop
open Classical in
def stay (x : Input) (g : Mask) : Input := fun k => if g k then x k else 0
open Classical in
def gone (x : Input) (g : Mask) : Input := fun k => if g k then 0 else x k

theorem conserve (x : Input) (g : Mask) : N (stay x g) + N (gone x g) = N x := by
  rw [N,N,N,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold stay gone;split <;> simp

theorem mask_w (x : Input) (n : N x = 1) (g : Mask) (d : N (gone x g) ≤ 1/729) :
    W x ≤ W (stay x g) + 4/27 := by
  let u := ((27:ℝ):ℂ) • gone x g
  have nu : N u ≤ 1 := by
    rw [show N u = _ from (scaling (gone x g) 27).1]
    linarith only [d]
  have z : N (stay x g) ≤ 1 := by
    have h : 0 ≤ N (gone x g) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [n,h,conserve x g]
  have ns (t : ℝ) : N (line (stay x g) u t) ≤ 1+t^2 := by
    have e : N (line (stay x g) u t) = N (stay x g) + t^2*N u := by
      simp only [N, line, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold u
      rw [Pi.smul_apply,smul_eq_mul]
      unfold gone stay
      split
      · simp
      simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [e]
    exact add_le_add z (mul_le_of_le_one_right (sq_nonneg t) nu)
  have ex : line (stay x g) u (1/27) = x := by
    funext i
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul]
    norm_num
    unfold stay gone
    split <;> simp
  have h := cut27 (stay x g) u z nu ns
  rwa [ex] at h

end LinearF
#check LinearF.envelope
#print axioms LinearF.envelope
#check LinearF.cut27
#print axioms LinearF.cut27
#check LinearF.conserve
#print axioms LinearF.conserve
#check LinearF.mask_w
#print axioms LinearF.mask_w
