import Ten.Pairs
import Ten.SecondMask

/- The orbital complement of a blade fixes a six-dimensional subspace.
   Only complementary pairs lying entirely inside that subspace contribute
   to its Euler equation. Retain the complex amplitudes until taking norms. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

abbrev PairSpace := EuclideanSpace ℂ (Orb × Orb)
def allowedPairs (j : Fin 210) :=
  Finset.univ.filter fun q : Orb × Orb =>
    q.1 ∉ (numbering j).val ∧ q.2 ∉ (numbering j).val

def maskedForm (x : Input) (E : Finset (Orb × Orb)) : PairSpace :=
  WithLp.toLp 2 fun q => if q ∈ E then CPair.coeff (load x) q.1 q.2 else 0

def bladeForm (x : Input) (j : Fin 210) : PairSpace :=
  WithLp.toLp 2 fun q => bladeMixed x j q.1 q.2

def outsideMass (x : Input) (j : Fin 210) :=
  ∑ a, ∑ b, if a < b ∧ a ∉ (numbering j).val ∧ b ∉ (numbering j).val then missing x a b else 0

theorem bladeFormNorm (x : Input) (j : Fin 210) :
    ‖bladeForm x j‖^2 = 2*disjointMass x j := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  exact blade_mixed_mass x j

theorem maskedFormNorm (x : Input) (j : Fin 210) :
    ‖maskedForm x (allowedPairs j)‖^2 = 2*outsideMass x j := by
  let f (a b : Orb) := if a < b ∧ a ∉ (numbering j).val ∧ b ∉ (numbering j).val
    then missing x a b else 0
  have term (a b : Orb) :
      ‖maskedForm x (allowedPairs j) (a,b)‖^2 = f a b + f b a := by
    by_cases ha : a ∈ (numbering j).val
    · simp [maskedForm,allowedPairs,f,ha]
    by_cases hb : b ∈ (numbering j).val
    · simp [maskedForm,allowedPairs,f,hb]
    change ‖if (a,b) ∈ allowedPairs j then CPair.coeff (load x) a b else 0‖^2 = _
    rw [if_pos (by simp [allowedPairs,ha,hb])]
    change missing x a b = _
    rcases lt_trichotomy a b with l|e|g
    · simp [f,l,ha,hb,not_lt.mpr l.le]
    · subst b
      simp [missing_diag,f]
    · simp [f,g,ha,hb,not_lt.mpr g.le,missing_sym x b a]
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [term,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun a b => f b a),←two_mul]
  rfl

theorem maskedInner (x : Input) (j : Fin 210) (E : Finset (Orb × Orb))
    (sub : allowedPairs j ⊆ E) :
    ⟪maskedForm x E,bladeForm x j⟫_ℂ = 2*bladeContraction x j := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,bladeContraction,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply]
  change bladeMixed x j a b * conj (if (a,b) ∈ E then CPair.coeff (load x) a b else 0) = _
  by_cases h : (a,b) ∈ E
  · rw [if_pos h,mul_comm]
  have z : bladeMixed x j a b = 0 := by
    rw [blade_top]
    have ne : (a,b) ∉ allowedPairs j := fun e => h (sub e)
    have b0 : b ∉ (numbering j).valᶜ ∨ a ∉ ((numbering j).valᶜ.erase b) := by
      by_cases u : b ∈ (numbering j).valᶜ
      · exact Or.inr fun v => ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_compl.mp (Finset.mem_erase.mp v).2,Finset.mem_compl.mp u⟩)
      · exact Or.inl u
    rcases b0 with b0|a0
    · rw [put_at,if_neg b0,mul_zero]
    · rw [put_at,put_at,if_neg a0,mul_zero,ite_self,mul_zero]
  rw [z,zero_mul,mul_zero]

theorem bladeBound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    (bladeWeight x k j)^2*‖x j‖^2 ≤ outsideMass x j * disjointMass x j := by
  have cs := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜:=ℂ) (maskedForm x (allowedPairs j)) (bladeForm x j)) 2
  rw [maskedInner _ _ _ (by exact fun _ h => h),bladeStationarity x n p dg k s j,
    norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,mul_pow,maskedFormNorm,bladeFormNorm] at cs
  linarith only [cs]

def crossMass (x : Input) (j : Fin 210) :=
  ∑ a, ∑ b, if a ∉ (numbering j).val ∧ b ∈ (numbering j).val then missing x a b else 0

theorem outsideExact (x : Input) (j : Fin 210) :
    2*outsideMass x j + (∑ i ∈ (numbering j).val, (W x - w x i)) + crossMass x j = 2*W x := by
  let A := (numbering j).val
  have term (a b : Orb) :
      ‖maskedForm x (allowedPairs j) (a,b)‖^2 + (if a ∈ A then missing x a b else 0) +
        (if a ∉ A ∧ b ∈ A then missing x a b else 0) = missing x a b := by
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
      simp only [maskedForm,allowedPairs,PiLp.toLp_apply,Finset.mem_filter,Finset.mem_univ,true_and,
        show (numbering j).val = A from rfl,ha,hb,not_true_eq_false,not_false_eq_true,
        false_and,true_and,if_false,if_true,norm_zero,missing] <;> ring
  have sums (a : Orb) : (∑ b, if a ∈ A then missing x a b else 0) = if a ∈ A then W x - w x a else 0 := by
    by_cases ha : a ∈ A <;> simp [ha,missing_row]
  have z := Finset.sum_congr (s₁:=Finset.univ) rfl fun a _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun b _ => term a b
  simp only [Finset.sum_add_distrib,sums,Finset.sum_ite_mem,Finset.univ_inter,missing_total] at z
  rw [←maskedFormNorm,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  exact z

theorem outsideLe (x : Input) (j : Fin 210) :
    outsideMass x j + 1/2*(∑ i ∈ (numbering j).val, (W x - w x i)) ≤ W x := by
  have nn : 0 ≤ crossMass x j := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split
    · exact missing_nonneg x a b
    · exact le_rfl
  linarith only [outsideExact x j,nn]

end Ten
#check Ten.bladeFormNorm
#print axioms Ten.bladeFormNorm
#check Ten.maskedFormNorm
#print axioms Ten.maskedFormNorm
#check Ten.maskedInner
#print axioms Ten.maskedInner
#check Ten.bladeBound
#print axioms Ten.bladeBound
#check Ten.outsideExact
#print axioms Ten.outsideExact
#check Ten.outsideLe
#print axioms Ten.outsideLe
