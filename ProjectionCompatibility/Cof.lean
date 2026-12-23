import ProjectionCompatibility.Compression
import ProjectionCompatibility.Energy
import ProjectionCompatibility.Completion
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}

theorem line_deriv (D : Matrix M M K) (F H : Matrix (Rows r) M K) :
    HasDerivAt (fun t : K => g D (F + t • H)) (rowDer D F H) 0 := by
  let f (t : K) := (fun i => F i) + t • (fun i => H i)
  have he : f 0 = F := by simp [f]
  have hh : HasDerivAt f (fun i => H i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:K)).smul_const (fun i => H i)).const_add (fun i => F i))
  have hd := (frechet D (Matrix.of (f 0))).comp_hasDerivAt 0 hh
  rw [he] at hd
  exact hd

theorem row_left (D : Matrix M M K) (F H : Matrix (Rows r) M K)
    (A : Matrix (Rows r) (Rows r) K) :
    rowDer D (A * F) (A * H) = A.det * rowDer D F H := by
  have he : (fun t : K => g D (A * F + t • (A * H))) =
      fun t => A.det * g D (F + t • H) := by
    funext t
    rw [← g_left, Matrix.mul_add, Matrix.mul_smul]
  have hh := line_deriv D (A * F) (A * H)
  rw [he] at hh
  exact hh.unique ((line_deriv D F H).const_mul A.det)

variable [DecidableEq M]

def cof (D : Matrix M M K) (F : Matrix (Rows r) M K) : Matrix (Rows r) M K :=
  Matrix.of fun i j => g D (F.updateRow i (Pi.single j 1))

theorem replace_dot (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (i : Rows r) (v : M → K) : g D (F.updateRow i v) = v ⬝ᵥ cof D F i := by
  have hv : v = ∑ j : M, v j • (Pi.single j 1 : M → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← alt_apply]
  change alt r D (Function.update (fun k => F k) i v) = _
  conv_lhs => rw [hv,AlternatingMap.map_update_sum]
  apply sum_congr rfl
  intro j _
  rw [AlternatingMap.map_update_smul]
  exact congrArg (v j * ·) (alt_apply D (F.updateRow i (Pi.single j 1)))

theorem derivative_dot (D : Matrix M M K) (F H : Matrix (Rows r) M K) :
    rowDer D F H = ∑ i, H i ⬝ᵥ cof D F i := by
  rw [row_formula]
  simp_rw [replace_dot]

theorem cof_pair (D : Matrix M M K) (F : Matrix (Rows r) M K) (i j : Rows r) :
    F j ⬝ᵥ cof D F i = if j=i then g D F else 0 := by
  rw [← replace_dot]
  by_cases h : j=i
  · subst j; simp
  · rw [if_neg h,← alt_apply]
    apply AlternatingMap.map_eq_zero_of_eq _ _ _ h
    simp [h]

theorem cof_rowspace (D : Matrix M M K) (U : Matrix (Rows r) M K) (i : Rows r) :
    cof D U i ᵥ* Uᵀ = Pi.single i (g D U) := by
  funext j
  change cof D U i ⬝ᵥ U j = _
  rw [Pi.single_apply,dotProduct_comm,cof_pair]

theorem split_cof (D : Matrix M M K) (U : Matrix (Rows r) M K) (hu : U * Uᴴ = 1)
    (i : Rows r) : sq (cof D U i) =
    ‖g D U‖^2 + sq (cof D U i - g D U • star (U i)) := by
  rw [column_pythagoras (tr_orth hu),cof_rowspace]
  have h : (Pi.single i (g D U) : Rows r → K) ᵥ* Uᵀᴴ = g D U • star (U i) := by
    ext j
    simp [vecMul,dotProduct,Pi.single_apply]
  rw [h]
  simp [sq,Pi.single_apply,apply_ite norm,ite_pow]

theorem cof_change (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (A : Matrix (Rows r) (Rows r) K) :
    Aᵀ * cof D (A * F) = A.det • cof D F := by
  ext i j
  let H : Matrix (Rows r) M K := Matrix.of fun x y => if y=j then (if x=i then 1 else 0) else 0
  have he := row_left D F H A
  rw [derivative_dot,derivative_dot] at he
  simp [H,dotProduct,mul_apply, mul_ite,ite_mul] at he
  simpa [mul_apply] using he

theorem mass_cof_change (D : Matrix M M K) (F : Matrix (Rows r) M K)
    {A : Matrix (Rows r) (Rows r) K} (ha : Aᴴ * A = 1) :
    mass (cof D (A * F)) = mass (cof D F) := by
  rw [← mass_left (tr_orth (Matrix.mul_eq_one_comm.mp ha)),cof_change,mass_smul,norm_det ha]
  simp
end
end FullPf
