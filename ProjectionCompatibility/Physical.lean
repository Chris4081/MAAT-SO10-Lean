import ProjectionCompatibility.Attain
namespace FullPf
open Matrix Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}
    {X : Space K r M} {D : Matrix M M K} {m q : ℝ}

def idx (r : ℕ) := 2*r-2
def P (r : ℕ) := (1/(r:ℝ))^r
def L (r : ℕ) := (2:ℝ)^r / base (idx r)
def p (D : Matrix M M K) (F : Matrix (Rows r) M K) := ‖pf ((2:K) • (F * D * Fᵀ))‖
def pFun (D : Matrix M M K) (X : Space K r M) := p D (mat X)
def gradSq (D : Matrix M M K) (F : Matrix (Rows r) M K) :=
  ‖sgrad (pFun D) (pack F)‖^2
def u (r : ℕ) (m q : ℝ) := branch (idx r) ((q / (m*L r))^2)
def T (r : ℕ) (m q : ℝ) := timeAt (idx r) (q / (m*L r))
def G (r : ℕ) (m q : ℝ) := (m*L r)^2 * rate (idx r) (u r m q)

lemma index_add (hr : 0 < r) : idx r + 2 = 2*r := by unfold idx;omega
lemma P_pos (hr : 0 < r) : 0 < P r := by unfold P;positivity
lemma L_pos (r : ℕ) : 0 < L r := div_pos (by positivity) (base_pos _)
lemma L_sq (hr : 0 < r) :
    (L r)^2 = (2:ℝ)^(2*r) / ((2*r-1:ℕ):ℝ)^(2*r-1) := by
  have he : 2*r-1 = idx r+1 := by unfold idx;omega
  rw [L,div_pow,base_sq,← pow_mul,Nat.mul_comm r 2,he,Nat.cast_add,Nat.cast_one]

lemma cap_ratio (hr : 0 < r) (hm : 0 < m) :
    (m * P r / (m * L r))^2 = psi (idx r) (tip (idx r)) := by
  have he : (idx r:ℝ)+2 = 2*(r:ℝ) := by exact_mod_cast index_add hr
  rw [mul_div_mul_left _ _ hm.ne',P,L,peak,he,index_add hr,
    div_div_eq_mul_div, mul_comm _ (base _),mul_div_assoc,← div_pow,mul_pow,← pow_mul,
    Nat.mul_comm r 2,div_div,mul_comm (r:ℝ) 2]

lemma valid_iff (hr : 0 < r) (hm : 0 < m) :
    Valid (idx r) (q/(m*L r)) ↔ q ∈ Icc 0 (m * P r) := by
  have hd := mul_pos hm (L_pos r)
  have hc := div_pos (mul_pos hm (P_pos hr)) hd
  rw [Valid,← cap_ratio hr hm,Set.mem_Icc]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by simpa using (le_div_iff₀ hd).mp h,(div_le_div_iff_of_pos_right hd).mp (by nlinarith)⟩
  · rintro ⟨h,h'⟩
    exact ⟨div_nonneg h hd.le,pow_le_pow_left₀ (div_nonneg h hd.le) ((div_le_div_iff_of_pos_right hd).mpr h') _⟩

lemma p_factor (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    p D F = (2:ℝ)^r * ‖g D F‖ := by
  rw [p,pf_smul,norm_mul,norm_pow,g];simp

lemma normalized (hm : 0 < m) (D : Matrix M M K) (X : Space K r M) :
    f (idx r) D m X = pFun D X / (m*L r) := by
  rw [pFun,p_factor,f,amp,val,L]
  field_simp [base_pos (idx r)]

lemma p_scale (hm : 0 < m) (D : Matrix M M K) :
    (pFun (r:=r) D) = fun X => (m*L r) * f (idx r) D m X := by
  funext X
  rw [normalized hm,mul_div_cancel₀ _ (mul_pos hm (L_pos r)).ne']

lemma p_diff (hq : 0 < pFun D X) : DifferentiableAt ℝ (pFun D) X := by
  rw [p_scale (show (0:ℝ) < 1 by norm_num)]
  apply DifferentiableAt.const_mul
  apply f_diff
  rw [normalized one_pos]; exact div_pos hq (mul_pos one_pos (L_pos _))

lemma grad_rescale (hm : 0 < m) (hq : 0 < pFun D X) :
    gradSq D (mat X) = (m*L r)^2 * ‖sgrad (f (idx r) D m) X‖^2 := by
  have hp : 0 < f (idx r) D m X := by rw [normalized hm];exact div_pos hq (mul_pos hm (L_pos _))
  have hg : gradient (pFun D) X = (m*L r) • gradient (f (idx r) D m) X := by
    apply ext_inner_right ℝ
    intro Y
    rw [real_inner_smul_left,grad_apply,grad_apply,p_scale hm,((f_diff hp).hasFDerivAt.const_mul _).fderiv]
    rfl
  have hh : sgrad (pFun D) X = (m*L r) • sgrad (f (idx r) D m) X := by
    rw [sgrad,sgrad,hg,real_inner_smul_left,smul_sub,smul_smul]
  rw [gradSq,pack_mat,hh,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem root_physical (hr : 0 < r) (hm : 0 < m) (hq : q ∈ Icc 0 (m * P r)) :
    u r m q ∈ Icc 0 (tip (idx r)) ∧
    ∀ x ∈ Icc 0 (tip (idx r)), q^2 = m^2 * (L r)^2 * psi (idx r) x ↔ x = u r m q := by
  have hv := (valid_iff hr hm).mpr hq
  have hb := branch_valid ⟨sq_nonneg _,hv.2⟩
  refine ⟨hb.1,fun x hx => ?_⟩
  rw [← mul_pow,mul_comm _ (psi _ x),← div_eq_iff (pow_ne_zero 2 (mul_pos hm (L_pos r)).ne'),← div_pow]
  exact ⟨fun h => (psi_mono _).injOn hx hb.1 (h.symm.trans hb.2.symm),by rintro rfl;exact hb.2.symm⟩
end
end FullPf
