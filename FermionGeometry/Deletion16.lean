import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
noncomputable section
namespace Deletion16
open scoped Real InnerProductSpace
set_option maxHeartbeats 2600000

/- Real rotations suffice, including on the underlying real space of a
   complex Hilbert space. The equalizer diagonalizes no matrix. -/
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def rot (x y : E) (t : ℝ) : E := Real.cos t • x + Real.sin t • y
def HasRotationTrace (A : E → ℝ) : Prop :=
  ∀ x y t, A (rot x y t) + A (rot y (-x) t) = A x + A y

theorem norm_trace (U : E →ₗ[ℝ] F) :
    HasRotationTrace (fun x => ‖U x‖^2) := by
  intro x y t
  simp only [rot,map_add,map_smul,map_sub,smul_neg,← sub_eq_add_neg]
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm (U y)]
  linarith only [congrArg (fun z => z*(‖U x‖^2+‖U y‖^2)) (Real.cos_sq_add_sin_sq t)]

private lemma norm_rot {x y : E} (px : ‖x‖ = 1) (py : ‖y‖ = 1)
    (xy : ⟪x,y⟫_ℝ = 0) (t : ℝ) : ‖rot x y t‖ = 1 := by
  have a : ‖rot x y t‖^2 = 1 := by
    simp only [rot,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      xy,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,px,py]
    linarith only [Real.cos_sq_add_sin_sq t]
  nlinarith only [a,norm_nonneg (rot x y t)]

private lemma equalize (f : ℝ → ℝ) (cf : Continuous f) :
    ∃ t, 2*f t = f 0 + f (π/2) := by
  have b : (f 0+f (π/2))/2 ∈ Set.uIcc (f 0) (f (π/2)) := by
    rw [Set.mem_uIcc]
    rcases le_total (f 0) (f (π/2)) with l | l
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨t,_,e⟩ := intermediate_value_uIcc cf.continuousOn b
  exact ⟨t,by linarith only [e]⟩

theorem two_axes {A R : E → ℝ} (ca : Continuous A) (ta : HasRotationTrace A)
    (tr : HasRotationTrace R) (h : ∀ u, ‖u‖=1 → R u ≤ (A u)^2)
    {x y : E} (px : ‖x‖=1) (py : ‖y‖=1) (xy : ⟪x,y⟫_ℝ = 0) :
    R x + R y ≤ (A x+A y)^2/2 := by
  obtain ⟨t,eq⟩ := equalize (fun s => A (rot x y s)) (ca.comp (by unfold rot;fun_prop))
  simp only [show rot x y 0 = x by simp [rot],
    show rot x y (π/2) = y by simp [rot]] at eq
  have eq' : A (rot y (-x) t) = A (rot x y t) := by linarith only [ta x y t,eq]
  have b := h _ (norm_rot px py xy t)
  have c := h _ (norm_rot py (show ‖-x‖=1 by simpa) (by rw [inner_neg_right,real_inner_comm,xy,neg_zero]) t)
  rw [eq'] at c
  rw [← tr x y t, ← eq]
  linarith only [b,c]

theorem four_axes {A R : E → ℝ} (ca : Continuous A) (ta : HasRotationTrace A)
    (tr : HasRotationTrace R) (h : ∀ u, ‖u‖=1 → R u ≤ (A u)^2)
    {e : Fin 4 → E} (orth : Orthonormal ℝ e) :
    (∑ i, R (e i)) ≤ (∑ i, A (e i))^2/4 := by
  obtain ⟨t,eq⟩ := equalize (fun s => A (rot (e 0) (e 2) s)+A (rot (e 1) (e 3) s))
    (by unfold rot;fun_prop)
  have h0 (x y : E) : rot x y 0 = x := by simp [rot]
  have hp (x y : E) : rot x y (π/2) = y := by simp [rot]
  simp only [h0,hp] at eq
  have a (i j : Fin 4) (ij : i ≠ j) := norm_rot (orth.norm_eq_one i)
    (orth.norm_eq_one j) (orth.inner_eq_zero ij) t
  have b (i j : Fin 4) (ij : i ≠ j) :=
    norm_rot (orth.norm_eq_one i) (show ‖-e j‖ = 1 by rw [norm_neg,orth.norm_eq_one])
      (by rw [inner_neg_right,orth.inner_eq_zero ij,neg_zero]) t
  have p := two_axes ca ta tr h (a 0 2 (by decide)) (a 1 3 (by decide)) (by
    simp only [rot,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,(orthonormal_iff_ite.mp orth)]; split_ifs <;> first | contradiction | norm_num)
  have q := two_axes ca ta tr h (b 2 0 (by decide)) (b 3 1 (by decide)) (by
    simp only [rot,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,inner_neg_left,inner_neg_right,(orthonormal_iff_ite.mp orth)]; split_ifs <;> first | contradiction | norm_num)
  have eq' : A (rot (e 2) (-e 0) t) + A (rot (e 3) (-e 1) t) =
      A (rot (e 0) (e 2) t) + A (rot (e 1) (e 3) t) := by
    linarith only [ta (e 0) (e 2) t, ta (e 1) (e 3) t,eq]
  rw [eq'] at q
  rw [Fin.sum_univ_four, Fin.sum_univ_four, add_assoc (A (e 0)+A (e 1)),← eq]
  linarith only [p,q,tr (e 0) (e 2) t,tr (e 1) (e 3) t]

theorem trace_bound [FiniteDimensional ℝ E] (U : E →ₗ[ℝ] F) (V : E →ₗ[ℝ] G)
    (h : ∀ u, ‖u‖=1 → ‖V u‖ ≤ ‖U u‖^2)
    {e : Fin 4 → E} (orth : Orthonormal ℝ e) :
    (∑ i, ‖V (e i)‖^2) ≤ (∑ i, ‖U (e i)‖^2)^2/4 :=
  four_axes (by exact U.continuous_of_finiteDimensional.norm.pow 2)
    (norm_trace U) (norm_trace V) (fun u hu => pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2) orth

end Deletion16
