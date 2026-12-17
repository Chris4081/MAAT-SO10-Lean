import MAATSO10.Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

def rotCol (j k : Axis) (t : ℝ) (i : Axis) : Vec :=
  if i=j then Real.cos t • (Pi.single j 1 : Vec)+Real.sin t • (Pi.single k 1 : Vec)
  else if i=k then Real.cos t • (Pi.single k 1 : Vec)-Real.sin t • (Pi.single j 1 : Vec)
  else Pi.single i 1

def plane (j k : Axis) (t : ℝ) : Rotation := Matrix.of (fun a i => rotCol j k t i a)

lemma plane_orth (j k : Axis) (h : j ≠ k) (t : ℝ) :
    plane j k t * (plane j k t)ᵀ = 1 := by
  apply Matrix.mul_eq_one_comm.mp
  ext i l
  change (rotCol j k t i) ⬝ᵥ (rotCol j k t l) = _
  rw [Matrix.one_apply]
  unfold rotCol
  split_ifs with a b c d e f <;>
    simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,single_dotProduct,Pi.single_apply,smul_eq_mul] <;>
    subst_vars <;> simp_all [Ne.symm] <;>
    first | ring1 | nlinarith only [Real.cos_sq_add_sin_sq t]

lemma plane_apply {a b c j k : Axis} (haj : a ≠ j) (hak : a ≠ k)
    (hbj : b ≠ j) (hbk : b ≠ k) (hcj : c ≠ j) (hck : c ≠ k)
    (x : Four) (t : ℝ) :
    e (changeAxes (plane j k t) x) a b c j =
      Real.cos t * e x a b c j + Real.sin t * e x a b c k := by
  change op (changeAxes _ _) (a,b) (c,j) = _
  rw [change_op]
  change pull (plane j k t) x (a,b) (c,j) = _
  rw [pull_sum]
  simp [plane,rotCol,haj,hak,hbj,hbk,hcj,hck,Pi.single_apply,mul_add,Finset.sum_add_distrib]
  ring

lemma N_sub_first (v : ℝ) (p : Four) :
    N (p-X₀ v) = N p + v^2 - 2*v*p first := by
  have hn := (reference_data v).1
  have hm : (∑ i, p i * X₀ v i) = v*p first := by
    simp [X₀,unit_single,Pi.single_apply,mul_comm]
  rw [N_coords,N_coords]
  rw [N_coords] at hn
  simp only [Pi.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,hm,hn]; ring

theorem change_scale (g : Rotation) (r : ℝ) (x : Four) :
    changeAxes g (r • x) = r • changeAxes g x := by
  apply op_injective
  simp only [change_op,op_scale,Matrix.mul_smul,Matrix.smul_mul]

theorem change_sub (g : Rotation) (p q : Four) :
    changeAxes g (p-q) = changeAxes g p - changeAxes g q := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ q,change_add,change_scale,neg_one_smul,sub_eq_add_neg]

theorem change_orbit {v : ℝ} (hv : 0 < v) {x : Four} (hx : Orbit v x)
    {g : Rotation} (hg : g*gᵀ = 1) : Orbit v (changeAxes g x) := by
  rw [orbit_iff hv,oN g hg,oD g hg]
  exact (orbit_iff hv x).mp hx

theorem change_nearest {v : ℝ} (hv : 0 < v) {x p : Four} (h : Nearest v p x)
    {g : Rotation} (hg : g*gᵀ = 1) : Nearest v (changeAxes g p) (changeAxes g x) := by
  refine ⟨change_orbit hv h.1 hg,?_⟩
  intro z hz
  have hh : gᵀ*(gᵀ)ᵀ = 1 := by rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp hg
  have he : changeAxes g (changeAxes gᵀ z) = z := by
    simpa only [Matrix.transpose_transpose] using change_inv _ hh z
  have le := h.2 _ (change_orbit hv hz hh)
  rw [← change_sub,oN g hg]
  rw [← oN g hg (p-changeAxes gᵀ z),change_sub,he] at le
  exact le

theorem first_max {v : ℝ} (hv : 0 < v) {p : Four} (h : Nearest v p (X₀ v))
    {g : Rotation} (hg : g*gᵀ = 1) : changeAxes g p first ≤ p first := by
  have hh : gᵀ*(gᵀ)ᵀ = 1 := by rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp hg
  have le := h.2 _ (change_orbit hv (reference_mem v) hh)
  have he : changeAxes g (changeAxes gᵀ (X₀ v)) = X₀ v := by
    simpa only [Matrix.transpose_transpose] using change_inv _ hh (X₀ v)
  rw [← oN g hg (p-changeAxes gᵀ _),change_sub,he,N_sub_first,N_sub_first,oN g hg] at le
  apply le_of_mul_le_mul_left _ hv
  linarith
end MAAT
