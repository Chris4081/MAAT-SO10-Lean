import ProjectionCompatibility.Metric
namespace FullPf
open Matrix PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
  {X Y : Space K r M} {D : Matrix M M K} {m : ℝ}

/-- Projection of the actual real gradient. Used at differentiability points only. -/
def sgrad (f : Space K r M → ℝ) (X : Space K r M) :=
  gradient f X - inner ℝ (gradient f X) X • X

theorem sgrad_sq (f : Space K r M → ℝ) (hx : ‖X‖ = 1) :
    ‖sgrad f X‖^2 + (inner ℝ (gradient f X) X)^2 = ‖gradient f X‖^2 := by
  rw [sgrad,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hx,mul_one,sq_abs]
  ring

theorem sgrad_bound (f : Space K r M → ℝ) (hy : ‖Y‖ = 1) (ht : inner ℝ X Y = 0) :
    |fderiv ℝ f X Y| ≤ ‖sgrad f X‖ := by
  have h := abs_real_inner_le_norm (sgrad f X) Y
  rw [hy,mul_one] at h
  convert h using 2
  rw [sgrad,inner_sub_left,real_inner_smul_left,ht,mul_zero,sub_zero,grad_apply]

def f (k : ℕ) (D : Matrix M M K) (m : ℝ) (X : Space K r M) := amp D (base k / m) X
lemma f_nonneg (k : ℕ) (D : Matrix M M K) (hm : 0 < m) (X : Space K r M) :
    0 ≤ f k D m X := mul_nonneg (div_pos (base_pos _) hm).le (norm_nonneg _)
lemma f_cont (k : ℕ) (D : Matrix M M K) (m : ℝ) : Continuous (f (r:=r) k D m) :=
  amp_cont _ _
lemma f_ne (hp : 0 < f k D m X) : val D X ≠ 0 := by
  intro hh; simp [f,amp,hh] at hp
lemma f_diff (hp : 0 < f k D m X) : DifferentiableAt ℝ (f k D m) X :=
  amp_diff _ (f_ne hp)

lemma unit_mass (hx : ‖X‖ = 1) : mass (mat X) = 1 := by rw [← frob,hx,one_pow]

theorem f_bound (hk : k+2 = 2*r) (hs : Selected D r m) (hx : ‖X‖ = 1) :
    (f k D m X)^2 ≤ psi k (tip k) := value_bound hk hs (unit_mass hx)

theorem sphere_data (hk : k+2 = 2*r) (hs : Selected D r m) (hx : ‖X‖ = 1)
    (hp : 0 < f k D m X) {d : ℝ} (hd : |d| ≤ ‖sgrad (f k D m) X‖) :
    Data k (f k D m X) d := by
  classical
  apply scalar_link hk hs (unit_mass hx) rfl hp
  have h := sgrad_sq (f k D m) hx
  change d^2 + (amp D (base k / m) X)^2 * ((k:ℝ)+2)^2 ≤ _
  unfold f at h
  rw [grad_radial _ (f_ne hp),grad_norm _ (f_ne hp),← hk,Nat.cast_add,Nat.cast_ofNat] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  unfold f at hh
  linarith only [hh,h]

theorem sphere_upper (hk : k+2 = 2*r) (hs : Selected D r m) (hx : ‖X‖ = 1)
    (hp : 0 < f k D m X) :
    ‖sgrad (f k D m) X‖^2 ≤ rate k (branch k ((f k D m X)^2)) := by
  have hb := branch_valid ⟨sq_nonneg _,f_bound hk hs hx⟩
  exact profile hp (sphere_data hk hs hx hp (abs_of_nonneg (norm_nonneg _)).le) hb.1 hb.2

theorem path_bound {γ : ℝ → Space K r M} {t d : ℝ}
    (hγ : HasDerivAt γ Y t) (hy : ‖Y‖ = 1) (ht : inner ℝ (γ t) Y = 0)
    (hp : 0 < f k D m (γ t)) (hd : HasDerivAt (f k D m ∘ γ) d t) :
    |d| ≤ ‖sgrad (f k D m) (γ t)‖ := by
  rw [hd.unique ((f_diff hp).hasFDerivAt.comp_hasDerivAt t hγ)]
  exact sgrad_bound _ hy ht
end
end FullPf
