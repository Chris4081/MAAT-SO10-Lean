import Ten.Final
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
/- The masked two-form stores the conjugate of the polar coefficients.
   Accordingly the contraction below is bilinear in v and A, while the
   compensating exterior product uses conj(v). -/
def skewArray (A : PairSpace) : Prop := ∀ i j, A (i,j) = -A (j,i)

def hitPair (v : V Orb) (A : PairSpace) : V Orb :=
  WithLp.toLp 2 fun j => ∑ i, v i * A (i,j)

def pairSide (v q : V Orb) : PairSpace :=
  WithLp.toLp 2 fun p => conj (v p.1) * q p.2 - conj (v p.2) * q p.1

theorem sideSkew (v q : V Orb) : skewArray (pairSide v q) := by
  intro i j
  simp [pairSide]

theorem hitSkew (v : V Orb) {A : PairSpace} (ha : skewArray A) :
    ∑ i, v i * hitPair v A i = 0 := by
  let f (i j : Orb) := v i * (v j * A (j,i))
  have neg : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [ha j i]
    ring
  have zero : ∑ i, ∑ j, f i j = 0 := by
    linear_combination neg/2
  simpa only [hitPair,PiLp.toLp_apply,Finset.mul_sum,f] using zero

theorem hitSide (v : V Orb) {A : PairSpace} (ha : skewArray A) :
    hitPair v (pairSide v (hitPair v A)) = ((‖v‖^2:ℝ):ℂ) • hitPair v A := by
  have sq : (∑ i, v i * conj (v i)) = ((‖v‖^2:ℝ):ℂ) := by
    rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    simp only [Complex.mul_conj,Complex.sq_norm]
  let q := hitPair v A
  ext j : 1
  change (∑ i, v i * (conj (v i) * q j - conj (v j) * q i)) = ((‖v‖^2:ℝ):ℂ) * q j
  have zero : ∑ i, v i * q i = 0 := hitSkew v ha
  have eq (i : Orb) : v i * (conj (v i) * q j - conj (v j) * q i) =
      v i * conj (v i) * q j - conj (v j) * (v i * q i) := by ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sq,zero,mul_zero,sub_zero]

theorem sideDot (v q : V Orb) {A : PairSpace} (ha : skewArray A) :
    ⟪pairSide v q,A⟫_ℂ = 2 * ⟪q,hitPair v A⟫_ℂ := by
  let f (i j : Orb) := v i * A (i,j) * conj (q j)
  have term (i j : Orb) :
      ⟪pairSide v q (i,j),A (i,j)⟫_ℂ = f i j + f j i := by
    rw [RCLike.inner_apply]
    change A (i,j) * conj (conj (v i) * q j - conj (v j) * q i) = _
    unfold f
    rw [ha j i,map_sub,map_mul,map_mul,starRingEnd_self_apply,starRingEnd_self_apply]
    ring
  rw [PiLp.inner_apply,Fintype.sum_prod_type,PiLp.inner_apply]
  simp only [term,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=f),← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply]
  exact (Finset.sum_mul _ _ _).symm

theorem sideNorm (v : V Orb) {A : PairSpace} (ha : skewArray A) :
    ‖pairSide v (hitPair v A)‖^2 = 2*‖v‖^2*‖hitPair v A‖^2 := by
  have dot := sideDot v (hitPair v A) (sideSkew v (hitPair v A))
  rw [hitSide v ha,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at dot
  apply Complex.ofReal_injective
  push_cast
  rw [mul_assoc (2:ℂ)]
  push_cast at dot
  exact dot

def pairFree (v : V Orb) (A : PairSpace) : PairSpace :=
  ((‖v‖^2:ℝ):ℂ) • A - pairSide v (hitPair v A)

theorem freeNorm (v : V Orb) {A : PairSpace} (ha : skewArray A) :
    ‖pairFree v A‖^2 = ‖v‖^2*(‖v‖^2*‖A‖^2-2*‖hitPair v A‖^2) := by
  have dot : ⟪A,pairSide v (hitPair v A)⟫_ℂ = 2*((‖hitPair v A‖^2:ℝ):ℂ) := by
    rw [← inner_conj_symm,sideDot v _ ha,inner_self_eq_norm_sq_to_K,map_mul,map_ofNat]
    change 2 * conj ((‖hitPair v A‖:ℂ)^2) = _
    rw [map_pow,Complex.conj_ofReal,Complex.ofReal_pow]
  unfold pairFree
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_left,dot,sideNorm v ha,norm_smul,
    mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.conj_ofReal]
  rw [show ((‖v‖^2:ℝ):ℂ) * (2*((‖hitPair v A‖^2:ℝ):ℂ)) =
    ((‖v‖^2 * (2*‖hitPair v A‖^2):ℝ):ℂ) by push_cast; ring]
  rw [show ∀ z : ℝ, RCLike.re (z:ℂ) = z from fun _ => rfl]
  ring

theorem freeDot (v : V Orb) (A : PairSpace) {D : PairSpace} (hd : skewArray D)
    (zd : hitPair v D = 0) :
    ⟪pairFree v A,D⟫_ℂ = ((‖v‖^2:ℝ):ℂ) * ⟪A,D⟫_ℂ := by
  rw [pairFree,inner_sub_left,inner_smul_left,Complex.conj_ofReal,sideDot _ _ hd,zd,
    inner_zero_right,mul_zero,sub_zero]

end Seven
#check Seven.sideSkew
#print axioms Seven.sideSkew
#check Seven.hitSkew
#print axioms Seven.hitSkew
#check Seven.hitSide
#print axioms Seven.hitSide
#check Seven.sideDot
#print axioms Seven.sideDot
#check Seven.sideNorm
#print axioms Seven.sideNorm
#check Seven.freeNorm
#print axioms Seven.freeNorm
#check Seven.freeDot
#print axioms Seven.freeDot
