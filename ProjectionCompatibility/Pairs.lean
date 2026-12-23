import ProjectionCompatibility.KernelPf
namespace FullPf
open Matrix Equiv Finset
noncomputable section
variable {K E M : Type*} [Field K] {r : ℕ}

def turn (b : Bool) : Perm Bool := if b then swap false true else Equiv.refl Bool

def both (X : Matrix M (E × Bool) K) : Matrix M ((E × Bool) × Bool) K :=
  X.submatrix id (fun e => (e.1.1, turn e.1.2 e.2))

def weight (d : E → K) (e : E × Bool) : K :=
  d e.1 * ((Perm.sign (turn e.2) : ℤ) : K)

def skew [Fintype E] (d : E → K) (X : Matrix M (E × Bool) K) :=
  edge d X - (edge d X)ᵀ

theorem both_edges [Fintype E] (d : E → K) (X : Matrix M (E × Bool) K) :
    skew d X = edge (weight d) (both X) := by
  ext i j
  simp only [skew,sub_apply,transpose_apply,edge,of_apply,Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp [weight,turn,both]
  ring

theorem orient (d : E → K) (X : Matrix (Rows r) (E × Bool) K)
    (f : Fin r → E) (b : Fin r → Bool) :
    (∏ i, weight d (f i,b i)) * det (pick (both X) (fun i => (f i,b i))) =
      (∏ i, d (f i)) * det (pick X f) := by
  let σ := Equiv.prodCongrRight (fun i => turn (b i))
  have he : pick (both X) (fun i => (f i,b i)) = (pick X f).submatrix id σ := rfl
  have hh : (∏ i, weight d (f i,b i)) = (∏ i, d (f i)) * ((Perm.sign σ : ℤ) : K) := by
    unfold weight σ
    simp [prod_mul_distrib,Perm.sign_prodCongrRight]
  have hs : ((Perm.sign σ : ℤ) : K)^2 = 1 := by
    rw [← Int.cast_pow,← Units.val_pow_eq_pow_val, Int.units_sq]
    simp
  rw [hh,he,det_permute']
  linear_combination (∏ i, d (f i)) * det (pick X f) * hs

theorem permute_pairs (X : Matrix (Rows r) (E × Bool) K)
    (f : Fin r → E) (σ : Perm (Fin r)) :
    det (pick X (f ∘ σ)) = det (pick X f) := by
  let ρ := Equiv.prodCongrLeft (fun _ : Bool => σ)
  have he : pick X (f ∘ σ) = (pick X f).submatrix id ρ := rfl
  have hs : Perm.sign ρ = 1 := by
    rw [show ρ = Equiv.prodCongrLeft (fun _ : Bool => σ) from rfl, Perm.sign_prodCongrLeft,
      Fintype.prod_bool,Int.units_mul_self]
  rw [he,det_permute',hs]; simp

theorem pf_skew [Fintype E] [CharZero K] (d : E → K) (X : Matrix (Rows r) (E × Bool) K) :
    pf (skew d X) = (r.factorial : K)⁻¹ *
    ∑ f : Fin r → E, (∏ i, d (f i)) * det (pick X f) := by
  rw [both_edges, pf_edge]
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => E) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he (f : Fin r → E) (b : Fin r → Bool) :
      e.symm (f,b) = fun i => (f i,b i) := rfl
  simp_rw [he,orient, sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
  unfold denom
  rw [← mul_assoc, _root_.mul_inv_rev, mul_assoc _ ((2:K)^r)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2:K) ≠ 0)),mul_one]

/-- Pull a skew pairing back by arbitrary rectangular matrices. -/
theorem pullback [Fintype E] [Fintype M] {N : Type*} (d : E → K)
    (V : Matrix M (E × Bool) K) (F : Matrix N M K) :
    F * skew d V * Fᵀ = skew d (F * V) := by
  have hh : F * edge d V * Fᵀ = edge d (F * V) := by
    ext i j
    simp only [mul_apply,transpose_apply,edge,of_apply,mul_sum,sum_mul]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  unfold skew
  rw [Matrix.mul_sub,Matrix.sub_mul,← hh,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
end
end FullPf
