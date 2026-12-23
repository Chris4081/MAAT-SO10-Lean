import Mathlib
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M I N : Type*} [RCLike K] [Fintype M] [Fintype I] [Fintype N]

def sq (x : M → K) : ℝ := ∑ i, ‖x i‖^2
def mass (F : Matrix I M K) : ℝ := ∑ i, sq (F i)

lemma sq_nonneg' (x : M → K) : 0 ≤ sq x := sum_nonneg (fun _ _ => sq_nonneg _)
lemma sq_cast (x : M → K) : (sq x:K) = star x ⬝ᵥ x := by
  simp [sq,dotProduct,RCLike.star_def,RCLike.conj_mul]

lemma sq_star (x : M → K) : sq (star x) = sq x := by simp [sq]
lemma sq_smul (t : K) (x : M → K) : sq (t • x) = ‖t‖^2 * sq x := by
  simp [sq,norm_mul,mul_pow,mul_sum]
lemma sq_smul_real (t : ℝ) (x : M → K) : sq (t • x) = t^2 * sq x := by
  simp [sq,norm_smul,mul_pow,mul_sum]

lemma mass_smul (t : K) (F : Matrix I M K) : mass (t • F) = ‖t‖^2 * mass F := by
  simp [mass,sq,norm_mul,mul_pow,mul_sum]
lemma mass_transpose (F : Matrix I M K) : mass Fᵀ = mass F := by
  unfold mass sq
  simp only [transpose_apply]
  rw [sum_comm]
lemma mass_star (F : Matrix I M K) : mass Fᴴ = mass F := by
  rw [← mass_transpose F]
  simp [mass,sq]

lemma sq_add_orth (v w : M → K) (h : star w ⬝ᵥ v = 0) : sq (v+w) = sq v + sq w := by
  apply RCLike.ofReal_injective (K:=K)
  have he : star v ⬝ᵥ w = 0 := by rw [star_dotProduct,h,star_zero]
  rw [RCLike.ofReal_add,sq_cast,sq_cast,sq_cast,star_add,add_dotProduct,
    dotProduct_add,dotProduct_add,he,h,add_zero,zero_add]

lemma ortho_cols [DecidableEq M] {A : Matrix I M K} (ha : Aᴴ * A = 1)
    (x : M → K) : sq (A *ᵥ x) = sq x := by
  apply RCLike.ofReal_injective (K:=K)
  rw [sq_cast,sq_cast,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,ha,one_mulVec]

lemma ortho_rows [DecidableEq I] {A : Matrix I M K} (ha : A * Aᴴ = 1)
    (x : I → K) : sq (x ᵥ* A) = sq x := by
  rw [← sq_star,star_vecMul,ortho_cols (A:=Aᴴ) (by rwa [conjTranspose_conjTranspose]),sq_star]

lemma mass_left [DecidableEq I] {A : Matrix N I K} (ha : Aᴴ * A = 1)
    (B : Matrix I M K) : mass (A * B) = mass B := by
  rw [← mass_transpose,← mass_transpose B]
  apply sum_congr rfl
  intro i _
  exact ortho_cols ha (B.col i)

lemma mass_right [DecidableEq I] {A : Matrix I N K} (ha : A * Aᴴ = 1)
    (B : Matrix M I K) : mass (B * A) = mass B := by
  apply sum_congr rfl
  intro i _
  exact ortho_rows ha (B i)

lemma column_pythagoras [DecidableEq I] {A : Matrix M I K} (ha : Aᴴ * A = 1)
    (v : M → K) : sq v = sq (v ᵥ* A) + sq (v-(v ᵥ* A) ᵥ* Aᴴ) := by
  let b := v ᵥ* A
  have he : (v-b ᵥ* Aᴴ) ᵥ* A = 0 := by rw [sub_vecMul,vecMul_vecMul,ha,vecMul_one]; exact sub_self _
  have hor : star (v-b ᵥ* Aᴴ) ⬝ᵥ (b ᵥ* Aᴴ) = 0 := by
    rw [vecMul_conjTranspose,star_dotProduct_star,dotProduct_comm,dotProduct_mulVec,← vecMul_conjTranspose,he,zero_dotProduct,star_zero]
  have hh := sq_add_orth _ _ hor
  rw [add_sub_cancel,ortho_rows (A:=Aᴴ) (by rwa [conjTranspose_conjTranspose])] at hh
  exact hh

lemma bessel [DecidableEq I] {A : Matrix M I K} (ha : Aᴴ * A = 1)
    (v : M → K) : sq (v ᵥ* A) ≤ sq v := by
  rw [column_pythagoras ha v]; exact le_add_of_nonneg_right (sq_nonneg' _)

omit [Fintype I] in
lemma tr_orth [DecidableEq I] {A : Matrix I M K} (ha : A * Aᴴ = 1) :
    Aᵀᴴ * Aᵀ = 1 := by rw [show Aᵀᴴ = Aᴴᵀ from rfl,← transpose_mul,ha,transpose_one]

omit [Fintype I] in
lemma tr_orth' [DecidableEq I] {A : Matrix M I K} (ha : Aᴴ * A = 1) :
    Aᵀ * Aᵀᴴ = 1 := by rw [show Aᵀᴴ = Aᴴᵀ from rfl,← transpose_mul,ha,transpose_one]

omit [Fintype I] in
lemma sq_frame [DecidableEq I] {A : Matrix I M K} (ha : A * Aᴴ = 1) (i : I) :
    sq (A i) = 1 := by
  apply RCLike.ofReal_injective (K:=K)
  rw [sq_cast,dotProduct_comm,RCLike.ofReal_one]
  change (A * Aᴴ) i i = _
  rw [ha,one_apply_eq]

end
end FullPf
