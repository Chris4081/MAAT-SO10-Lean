import MAATSO10.Projection
import MAATSO10.Simple
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

theorem change_C (g : Rotation) (hg : g*gᵀ = 1) (x : Four) :
    C (changeAxes g x) = C x := by
  have hu := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
  have he : op (changeAxes g x) = liftPair gᵀ * op x * (liftPair gᵀ)ᵀ := by
    rw [change_op,lift_trans,Matrix.transpose_transpose]
  have h₃ := trace₃ (changeAxes g x)
  simp only [he,conj_mul hu,conj_trace hu,trace₃] at h₃
  linarith

theorem change_add (g : Rotation) (x y : Four) :
    changeAxes g (x+y) = changeAxes g x + changeAxes g y := by
  apply op_injective
  simp only [change_op, op_add,Matrix.mul_add,Matrix.add_mul]

theorem change_inv (g : Rotation) (hg : g*gᵀ = 1) (x : Four) :
    changeAxes gᵀ (changeAxes g x) = x := by
  have hu := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
  rw [lift_trans,Matrix.transpose_transpose] at hu
  apply op_injective
  rw [change_op,change_op,lift_trans,Matrix.transpose_transpose,← mul_assoc,← mul_assoc,
      hu,one_mul,mul_assoc,hu,mul_one]

theorem change_dot (g : Rotation) (hg : g*gᵀ = 1) (x y : Four) :
    (∑ i, changeAxes g x i * changeAxes g y i) = ∑ i, x i * y i := by
  have h := (change_data g hg (x+y)).1
  have hx := (change_data g hg x).1
  have hy := (change_data g hg y).1
  simp only [change_add,N_coords,Pi.add_apply,add_sq,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum] at h hx hy
  linarith only [h,hx,hy]

def grad6 (x : Four) := pack (antisym (G4 x))

theorem grad6_eq (x y : Four) :
    (∑ i, grad6 x i*y i) = fderiv ℝ C x y / 3 := by
  have hy : y = ∑ i : Blade, y i • (Pi.single i 1 : Four) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h : fderiv ℝ C x y = ∑ i : Blade, y i * fderiv ℝ C x (Pi.single i 1) := by
    conv_lhs => rw [hy]
    rw [map_sum]; simp only [map_smul,smul_eq_mul]
  rw [h,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold grad6
  linear_combination -2 * y i * gradient_component x i

theorem grad_change (g : Rotation) (hg : g*gᵀ = 1) (x : Four) :
    grad6 (changeAxes g x) = changeAxes g (grad6 x) := by
  have hu := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
  have he (z : Four) : op (changeAxes g z) = liftPair gᵀ * op z * (liftPair gᵀ)ᵀ := by
    rw [change_op,lift_trans,Matrix.transpose_transpose]
  have eq (z : Four) : (∑ i, grad6 (changeAxes g x) i * z i) =
      ∑ i, changeAxes g (grad6 x) i * z i := by
    let y := changeAxes gᵀ z
    have hz : changeAxes g y = z := by
      simpa only [Matrix.transpose_transpose] using
        change_inv gᵀ (by rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp hg) z
    rw [← hz,change_dot g hg,grad6_eq,grad6_eq,cubic_derivative,cubic_derivative,
      he x,he y,conj_mul hu,conj_mul hu,conj_trace hu]
  funext i
  simpa [Pi.single_apply] using eq (Pi.single i 1)

theorem grad_norm (x : Four) : Z4 x = N (grad6 x)/4 := by
  rw [Z4_gradient,N_coords]
  simp only [gradientSq,gradient_component,div_pow,← Finset.sum_div,grad6]
  norm_num

def OInvariant (F : Four → ℝ) :=
  ∀ (g : Rotation), g*gᵀ = 1 → ∀ X, F (changeAxes g X) = F X

theorem o_to_so {F : Four → ℝ} (h : OInvariant F) : Invariant F := by
  intro g x y m
  have he : y = changeAxes gᵀ x := by
    apply op_injective
    rw [m.2.2,change_op,lift_trans,Matrix.transpose_transpose]
  rw [he,h _ (by rw [Matrix.transpose_transpose]; exact m.1)]

theorem oN : OInvariant N := fun g hg x => (change_data g hg x).1
theorem oC : OInvariant C := change_C
theorem oD : OInvariant D := fun g hg x => (change_data g hg x).2.1
theorem oP : OInvariant P := by
  intro g hg x
  rw [exterior_identity,exterior_identity,oD g hg,(change_data g hg x).2.2]
theorem oZ : OInvariant Z4 := by
  intro g hg x
  rw [grad_norm,grad_norm,grad_change g hg,oN g hg]

theorem degreeD : DegreeLE 4 D := by
  have qt : ∀ i j, DegreeLE 2 (fun x => T x i j) := by
    intro i j
    simp only [T_partial,partialTr]
    exact (DegreeLE.sum fun k => DegreeLE.gramQ (i,k) (j,k)).div _
  exact (DegreeLE.scale 4 DegreeLE.norm.sq).sub
    (DegreeLE.sum fun i => DegreeLE.sum fun j => (qt i j).sq)

theorem degreeZ : DegreeLE 4 Z4 := by
  have ht : DegreeLE 4 (fun x => twist (gram (Q x))) :=
    DegreeLE.sum fun i => DegreeLE.sum fun j =>
      (DegreeLE.gramQ i j).mul (DegreeLE.gramQ (i.1,j.1) (i.2,j.2))
  exact ((DegreeLE.sum fun i => DegreeLE.sum fun j => (DegreeLE.gramQ i j).sq).sub
    (DegreeLE.scale 2 ht)).div 32
end MAAT
