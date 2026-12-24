import Holes.Dual
/-! Particle-hole invariance of the two scalar quantities in the addendum.
    We sum over ordered indices for the two-body matrix, hence the factor 1/4. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def S (x : H ι) : ℝ := ∑ i, ∑ k, ‖one x i k‖ ^ 2
def Q (x : H ι) : ℝ := (∑ i, ∑ j, ∑ k, ∑ l, ‖two x i j k l‖ ^ 2) / 4

def count2 (n : ℕ) : ℝ := n * ((n:ℝ)-1) / 2
def delta (n : ℕ) (x : H ι) : ℝ := n - S x
def residual (n : ℕ) (x : H ι) : ℝ :=
  Q x - count2 n + ((n:ℝ)-2) * delta n x

-- Real pairing of Hermitian matrices in ordered coordinates.
def pairTwo (x y : H ι) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ⟪two x i j k l,two y i j k l⟫_ℝ
def pairOne (x y : H ι) : ℝ := ∑ i, ∑ k, ⟪one x i k,one y i k⟫_ℝ

theorem pairOne_self (x : H ι) : pairOne x x = S x := by
  simp [pairOne, S,real_inner_self_eq_norm_sq]

theorem pairTwo_self (x : H ι) : pairTwo x x = 4*Q x := by
  simp only [pairTwo,Q,real_inner_self_eq_norm_sq]
  ring

theorem pairOne_comm (x y : H ι) : pairOne x y = pairOne y x := by
  unfold pairOne
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm]

theorem pairTwo_comm (x y : H ι) : pairTwo x y = pairTwo y x := by
  unfold pairTwo
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_comm]

theorem pairOne_expand {m : ℕ} (x y : H ι) (hu : ‖x‖^2 = 1)
    (hy : grade m y) (hv : ‖y‖^2 = 1) :
    pairOne (dual x) y = m - pairOne x y := by
  have t := trace y hy hv
  unfold pairOne
  rw [← t,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (k : ι) : ⟪one (dual x) i k,one y i k⟫_ℝ =
      (if i=k then (one y i k).re else 0) - ⟪one x i k,one y i k⟫_ℝ := by
    rw [one_car _ hu,inner_sub_left]
    split <;> simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

theorem dual_delta {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) :
    delta m (dual x) = delta n x := by
  have hv := dual_unit x hu
  have hy := dual_grade x hx dim
  unfold delta
  rw [← pairOne_self, pairOne_expand x (dual x) hu hy hv,pairOne_comm,
    pairOne_expand x x hu hx hu,pairOne_self]
  ring

def comb (f : ι → ι → ℂ) (i j k l : ι) : ℂ :=
  (if j=l then f i k else 0) - (if j=k then f i l else 0)

theorem contract_right (f : ι → ι → ℂ) (y : H ι) (i j : ι) :
    (∑ k, ∑ l, ⟪comb f i j k l,two y i j k l⟫_ℝ) =
    2 * ∑ k, ⟪f i k,two y i j k j⟫_ℝ := by
  have A (k l : ι) :
      ⟪comb f i j k l,two y i j k l⟫_ℝ =
      (if j=l then ⟪f i k,two y i j k l⟫_ℝ else 0) -
      (if j=k then ⟪f i l,two y i j k l⟫_ℝ else 0) := by
    rw [comb,inner_sub_left]
    split_ifs <;> simp
  simp_rw [A,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun k l => if j=k then ⟪f i l,two y i j k l⟫_ℝ else 0)]
  have anti (l : ι) : two y i j j l = - two y i j l j := two_right y i j l j
  simp [anti,two_mul,sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem contract_comb {m : ℕ} (f : ι → ι → ℂ) (y : H ι) (hy : grade m y) :
    (∑ i, ∑ j, ∑ k, ∑ l, ⟪comb f i j k l,two y i j k l⟫_ℝ) =
    2*((m:ℝ)-1)*(∑ i, ∑ k, ⟪f i k,one y i k⟫_ℝ) := by
  simp_rw [contract_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inner_sum,contract_two _ hy]
  have e : ((m:ℂ)-1) * one y i k = ((m:ℝ)-1) • one y i k := by
    rw [Complex.real_smul]
    push_cast
    rfl
  rw [e,real_inner_smul_right,mul_assoc]

theorem pairTwo_expand {m : ℕ} (x y : H ι) (hy : grade m y) :
    pairTwo (dual x) y - pairTwo x y =
      2*((m:ℝ)-1)*(pairOne (dual x) y - pairOne x y) := by
  have h (i j k l : ι) : two (dual x) i j k l - two x i j k l =
      comb (one (dual x)) i j k l + comb (one x) j i k l := by
    rw [two_car,comb,comb]
    ring
  unfold pairTwo
  simp only [← Finset.sum_sub_distrib,← inner_sub_left]
  simp only [h,inner_add_left,Finset.sum_add_distrib]
  rw [contract_comb _ _ hy,Finset.sum_comm (f:=fun i j =>
    ∑ k, ∑ l, ⟪comb (one x) j i k l,two y i j k l⟫_ℝ)]
  have neg (i j k l : ι) : ⟪comb (one x) i j k l,two y j i k l⟫_ℝ =
      -⟪comb (one x) i j k l,two y i j k l⟫_ℝ := by
    rw [two_left,inner_neg_right]
  simp only [neg, Finset.sum_neg_distrib]
  rw [contract_comb _ _ hy]
  unfold pairOne
  ring

theorem dual_residual {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) :
    residual m (dual x) = residual n x := by
  have hy := dual_grade x hx dim
  have a := pairTwo_expand x (dual x) hy
  have b := pairTwo_expand x x hx
  have c := dual_delta x hx hu dim
  rw [pairTwo_self,pairTwo_comm x, pairOne_self, pairOne_comm x,
    pairOne_expand x x hu hx hu,pairOne_self] at a
  rw [pairTwo_self,pairOne_expand x x hu hx hu,pairOne_self] at b
  unfold residual count2 delta
  unfold delta at c
  linear_combination a/4 + b/4 + ((m:ℝ)-2-((m:ℝ)-1)/2)*c

#print axioms dual_delta
#print axioms dual_residual

end ParticleHole
