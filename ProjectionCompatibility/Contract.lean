import ProjectionCompatibility.Cof
import ProjectionCompatibility.Match
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M I N P : Type*} [RCLike K] [Fintype M] [Fintype I] [Fintype N] [Fintype P]
  {r h : ℕ}

def Short (D : Matrix I M K) := ∀ v, sq (v ᵥ* D) ≤ sq v
lemma Short.mul {D : Matrix I M K} {A : Matrix M N K} (h : Short D) (k : Short A) :
    Short (D * A) := by
  intro v
  rw [← vecMul_vecMul]
  exact (k _).trans (h _)

lemma Short.mass_le {D : Matrix I M K} (h : Short D) (A : Matrix N I K) :
    mass (A * D) ≤ mass A := sum_le_sum (fun i _ => h (A i))

lemma Short.entry {D : Matrix I M K} [DecidableEq I] (h : Short D) (i : I) (j : M) :
    ‖D i j‖^2 ≤ 1 := by
  have hh := h (Pi.single i 1)
  rw [single_one_vecMul] at hh
  have he : sq (Pi.single i (1:K)) = 1 := by
    simp [sq,Pi.single_apply,apply_ite norm,ite_pow]
  rw [he] at hh
  exact (single_le_sum (f:=fun k => ‖D i k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hh

lemma short_rows [DecidableEq I] {U : Matrix I M K} (hu : U * Uᴴ = 1) : Short U :=
  fun v => (ortho_rows hu v).le

lemma short_cols [DecidableEq I] {U : Matrix M I K} (hu : Uᴴ * U = 1) : Short U :=
  fun v => bessel hu v

lemma short_signed {V : Matrix M (Rows h) K} (hv : Vᴴ * V = 1)
    (e : Fin h → Bool) : Short (model (fun i => PCT.Profil.sign (e i)) V) := by
  let d := fun i => PCT.Profil.sign (e i)
  have he (i) : (d i:K)^2 = 1 := by unfold d PCT.Profil.sign; cases e i <;> norm_num
  have hb : blocks (K:=K) d * (blocks (K:=K) d)ᴴ = 1 := by
    rw [block_sq]
    simp_rw [he]
    exact diagonal_one
  rw [factor]
  exact ((short_cols hv).mul (short_rows hb)).mul (short_rows (tr_orth' hv))

def mon (t : Rows r → K) : Matrix (Rows r) (Rows r) K :=
  Matrix.of fun i j => if j = mate i then t i else 0

lemma mon_sq (t : Rows r → K) (i : Rows r) : sq (mon t i) = ‖t i‖^2 := by
  simp [mon,sq,apply_ite norm,ite_pow]

lemma short_mon (t : Rows r → K) (ht : ∀ i, ‖t i‖^2 ≤ 1) : Short (mon t) := by
  let e : Equiv.Perm (Rows r) := ⟨mate,mate,mate_invol,mate_invol⟩
  have he (i j : Rows r) : mate i = mate j ↔ i=j := e.injective.eq_iff
  intro v
  have hh (i : Rows r) : (v ᵥ* mon t) (mate i) = v i * t i := by
    simp [vecMul,dotProduct,mon,he,mul_ite]
  unfold sq
  rw [← Equiv.sum_comp e (fun j => ‖(v ᵥ* mon t) j‖^2)]
  apply sum_le_sum
  intro i _
  change ‖(v ᵥ* mon t) (mate i)‖^2 ≤ _
  rw [hh,norm_mul,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (ht i)

omit [Fintype M] in
lemma mon_action (t : Rows r → K) (B : Matrix (Rows r) M K) (i : Rows r) (j : M) :
    (mon t * B) i j = t i * B (mate i) j := by simp [mul_apply,mon,ite_mul]

def coWeight (K : Type*) [RCLike K] (d : Fin r → ℝ) (i : Rows r) : K :=
  (if i.2 then 1 else -1) * ∏ j ∈ univ.erase i.1, (d j:K)

theorem coWeight_sq (d : Fin r → ℝ) (i : Rows r) :
    ‖coWeight K d i‖^2 = ∏ j ∈ univ.erase i.1, (d j)^2 := by
  unfold coWeight
  rw [norm_mul,mul_pow,norm_prod,← prod_pow]
  simp [apply_ite norm]

theorem block_cof [DecidableEq M] {D : Matrix M M K} (hD : Dᵀ = -D)
    (U : Matrix (Rows r) M K) (d : Fin r → ℝ)
    (hb : U * D * Uᵀ = blocks d) :
    cof D U = mon (coWeight K d) * (U * D) := by
  ext i j
  let v : M → K := Pi.single j 1
  let B := U.updateRow i v
  have hrest (k l : Rows r) (hk : k ≠ i) (hl : l ≠ i) :
      (B * D * Bᵀ) k l = J (fun t => (d t:K)) k l := by
    unfold B
    rw [replace_outside _ _ _ _ _ _ hl,if_neg hk,hb]
    rfl
  have hx : (B * D * Bᵀ) i (mate i) = -(U * D) (mate i) j := by
    have hh : (B * D * Bᵀ) i (mate i) = -(B * D * Bᵀ) (mate i) i :=
      congrArg (fun A : Matrix (Rows r) (Rows r) K => A (mate i) i) (flip D hD B B)
    rw [hh]
    unfold B
    rw [updateRow_mul]
    change -((U * D).updateRow i (v ᵥ* D) (mate i) ⬝ᵥ (U.updateRow i v) i) = _
    rw [updateRow_self,updateRow_ne (mate_ne i)]
    simp [v]
  change pf (B * D * Bᵀ) = _
  rw [pf_isolated _ _ (flip D hD B B) i hrest,hx,mon_action,coWeight]
  split <;> ring
end
end FullPf
