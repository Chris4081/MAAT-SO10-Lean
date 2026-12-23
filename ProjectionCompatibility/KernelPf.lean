import Mathlib
/-! Pair-interleaved labels (i,false),(i,true). All transposes are bilinear. -/
namespace FullPf
open Matrix Equiv Finset
noncomputable section
abbrev Rows (r : ℕ) := Fin r × Bool
variable {K : Type*} [Field K] {r : ℕ}

def denom (K : Type*) [Field K] (r : ℕ) : K := (2:K)^r * r.factorial

lemma denom_ne (K : Type*) [Field K] [CharZero K] (r : ℕ) : denom K r ≠ 0 := by
  have hn := Nat.factorial_pos r
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hn.ne')

def pf (B : Matrix (Rows r) (Rows r) K) : K :=
  (denom K r)⁻¹ * ∑ σ : Perm (Rows r), ((Perm.sign σ : ℤ) : K) *
    ∏ i : Fin r, B (σ (i,false)) (σ (i,true))

theorem pf_smul (t : K) (B : Matrix (Rows r) (Rows r) K) :
    pf (t • B) = t^r * pf B := by
  unfold pf
  simp only [Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
    card_univ,Fintype.card_fin]
  rw [mul_left_comm (t^r)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

@[simp] theorem pf_two (B : Matrix (Rows r) (Rows r) K) :
    pf ((2:K) • B) = 2^r * pf B := pf_smul _ _

variable {E M : Type*} [Fintype E] [Fintype M]
/-- Each directed edge e is an outer product of its two columns. -/
def edge (d : E → K) (X : Matrix M (E × Bool) K) : Matrix M M K :=
  Matrix.of fun i j => ∑ e, d e * (X i (e,false) * X j (e,true))

def pick (X : Matrix M (E × Bool) K) (f : Fin r → E) : Matrix M (Rows r) K :=
  X.submatrix id (fun i => (f i.1,i.2))

theorem pf_edge (d : E → K) (X : Matrix (Rows r) (E × Bool) K) :
    pf (edge d X) = (denom K r)⁻¹ *
    ∑ f : Fin r → E, (∏ i, d (f i)) * det (pick X f) := by
  unfold pf
  congr 1
  have h (σ : Perm (Rows r)) :
      (∏ i : Fin r, edge d X (σ (i,false)) (σ (i,true))) =
      ∑ f : Fin r → E, (∏ i, d (f i)) * ∏ j : Rows r, pick X f (σ j) j := by
    unfold edge
    simp only [of_apply]
    rw [Fintype.prod_sum (κ:=fun _ : Fin r => E)]
    apply sum_congr rfl
    intro f _
    rw [prod_mul_distrib,Fintype.prod_prod_type]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [Fintype.prod_bool, mul_comm]
    rfl
  simp_rw [h, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [det_apply',mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

/-- All entries are directed edges, including zero and diagonal entries. -/
def doubleCols (F : Matrix (Rows r) M K) : Matrix (Rows r) ((M × M) × Bool) K :=
  F.submatrix id (fun p => if p.2 then p.1.2 else p.1.1)

theorem gram_edge (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    F * D * Fᵀ = edge (fun e : M × M => D e.1 e.2) (doubleCols F) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, edge, of_apply, doubleCols,
    submatrix_apply, id_eq, Bool.false_eq_true, if_false, if_true, Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

def sel (f : Fin r → M × M) (i : Rows r) : M := if i.2 then (f i.1).2 else (f i.1).1

theorem pf_gram (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    pf (F * D * Fᵀ) = (denom K r)⁻¹ *
    ∑ f : Fin r → M × M, (∏ i, D (f i).1 (f i).2) * det (F.submatrix id (sel f)) := by
  rw [gram_edge,pf_edge]; rfl

theorem pf_left (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (A : Matrix (Rows r) (Rows r) K) :
    pf ((A * F) * D * (A * F)ᵀ) = A.det * pf (F * D * Fᵀ) := by
  rw [pf_gram,pf_gram, mul_left_comm A.det]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  have he : (A * F).submatrix id (sel f) = A * F.submatrix id (sel f) := by
    ext i j
    simp [mul_apply]
  rw [he,det_mul]; ring

theorem pf_congr (D A : Matrix (Rows r) (Rows r) K) :
    pf (A * D * Aᵀ) = A.det * pf D := by
  simpa using pf_left D (1 : Matrix (Rows r) (Rows r) K) A

end
end FullPf
