import Connect.RadiusTransfer
import Connect.Threshold

/- The polynomial coefficients below are the coefficients of the actual
   complex four-form line. The outstanding matrix inequalities are gathered
   in RadiusGeometry. They make no assumption on the final purity score. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6500000

def RadiusGeometry : Prop :=
  ∀ u : Input, N u = 1 → Normal u → (∑ i, inner ℝ (starState i) (u i)) = 0 →
  ∀ r t k η M q b : ℝ, 0 < r → 0 < t → t^2 = 8*r^2 → t ≤ 1 →
    0 < k → k^2 = 2560/729 → t*A₁ u = 4*r*k*η →
    (∀ y : ℝ, level (line starState u y) =
      y*A₁ u + y^2*M + y^3*q + y^4*level u) →
    (∀ y : ℝ, energy (line starState u y) =
      y^2*Q u + y^3*b + y^4*energy u) →
    η^2 ≤ 1 ∧ ∃ A K J τ : ℝ, ∀ d ∈ radiusRows, d.lo ≤ η → η ≤ d.hi →
      radiusChecks d t k η (Q u) M A K J τ (r*(b-9*q)/36) (r*q/2) (S u) (W u)

theorem radius_level_smul (u : Input) (a : ℝ) : level (a • u) = a^4 * level u := by
  have e : a • u = (a:ℂ) • u := by ext; simp [Complex.real_smul]
  obtain ⟨n,s,_⟩ := scaling u a
  unfold level
  rw [e,n,s];ring

theorem wide_of_geometry (h : RadiusGeometry) : WideTube := by
  intro x n p U hu s sp gap near lt
  have small : gapSq x U < 2 := by linarith only [gap,sp]
  obtain ⟨a,z,_,e,rad,nrm,eq,dist⟩ := transversal x n U hu.1 hu.2 small
  change gapSq x U = _ at dist
  have hsa : a = s := by linarith only [dist,gap]
  subst a
  change s^2*(1+N z) = 1 at eq
  have nz : 0 < N z := by
    by_contra! hz
    linarith only [eq,lt,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hz]
  let r := Real.sqrt (N z)
  have rp : 0 < r := Real.sqrt_pos.mpr nz
  have rs : r^2 = N z := Real.sq_sqrt nz.le
  let u : Input := r⁻¹ • z
  have nu : N u = 1 := by
    simp only [N,u,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
    change (r⁻¹)^2 * N z = 1
    rw [inv_pow,rs,inv_mul_cancel₀ nz.ne']
  have norm : Normal u := by
    intro A ha
    simp only [u,Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum,nrm A ha,mul_zero]
  have radial : (∑ i, inner ℝ (starState i) (u i)) = 0 := by
    simp only [u,Pi.smul_apply,real_inner_smul_right,← Finset.mul_sum,rad,mul_zero]
  have el : Cut16.move U x = s • line starState u r := by
    rw [e]
    have ur : r • u = z := smul_inv_smul₀ rp.ne' z
    have le : line starState u r = starState+z := by
      rw [← ur]
      ext; simp [line,Complex.real_smul]
    rw [le]
  have nx : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu.1 x).trans n
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu.1 x
  obtain ⟨f,c⟩ := fixed_energy _ nx (p1.trans p)
  rw [p2,el,energy_smul] at f
  rw [el,radius_level_smul] at c
  have cl : level (line starState u r) = 0 := (mul_eq_zero.mp c).resolve_left (pow_ne_zero _ sp.ne')
  obtain ⟨M,q,lev⟩ := level_poly u
  obtain ⟨b,en,_⟩ := energy_poly u
  let t := Real.sqrt (8*r^2)
  let k := Real.sqrt (2560/729)
  have tp : 0 < t := by unfold t; positivity
  have ts : t^2 = 8*r^2 := Real.sq_sqrt (by positivity)
  have kp : 0 < k := by unfold k; positivity
  have ks : k^2 = 2560/729 := Real.sq_sqrt (by positivity)
  let η := t*A₁ u/(4*r*k)
  have et : t*A₁ u = 4*r*k*η := by unfold η; field_simp
  have ov : s^2*(1+t^2/8) = 1 := by rw [ts,rs];linarith only [eq]
  have tu : t ≤ 1 := le_of_sq_le_sq (by
    linarith only [near,ov,mul_le_mul_of_nonneg_right near (sq_nonneg t)]) (by norm_num)
  obtain ⟨eta,A,K,J,τ,checks⟩ := h u nu norm radial r t k η M q b rp tp ts tu kp ks et lev en
  let Z := Q u+r*b+r^2*energy u
  have score : 972*P₂ x-89 = 3*s^2*(1-s^2)*Z := by
    rw [en] at f
    have zz : s^4*r^2 = s^2*(1-s^2) := by rw [rs];linear_combination s^2*eq
    rw [mul_assoc (3:ℝ) (s^2) (1-s^2),← zz]
    unfold Z
    linarith only [f]
  refine radius_transfer tp kp.le ks ov near eta ?_ ?_ score ?_ checks
  · rw [lev,level,nu] at cl
    have qa : 4*k*η/t = A₁ u/r := by
      apply (div_eq_div_iff tp.ne' rp.ne').mpr
      linarith only [et]
    rw [ts,qa]
    field_simp
    apply mul_left_cancel₀ rp.ne'
    linarith only [cl]
  · unfold Z energy
    rw [nu,ts];ring
  · rw [S_purity]
    have w : W u = 2-32*P₁ u+36*P₂ u := Paper16.identity u nu
    linarith only [CPair.affine u nu,w]

end Connect
#check Connect.radius_level_smul
#print axioms Connect.radius_level_smul
#check Connect.wide_of_geometry
#print axioms Connect.wide_of_geometry
