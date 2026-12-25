import Ten.BladeBound
import Ten.ELNorm

/- Dualizing the six-form in a seven-dimensional subspace uses a vector
   with a single common phase choice. This controls all seven adjacent
   Euler coordinates together without an extra multiplicity factor. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

def insidePairs (S : Finset Orb) :=
  Finset.univ.filter fun q : Orb × Orb => q.1 ∈ S ∧ q.2 ∈ S

def pairMass (x : Input) (S : Finset Orb) := ‖maskedForm x (insidePairs S)‖^2/2

theorem pairMassFormula (x : Input) (S : Finset Orb) :
    pairMass x S = (∑ i ∈ S, ∑ j ∈ S, missing x i j)/2 := by
  have term (a b : Orb) : ‖maskedForm x (insidePairs S) (a,b)‖^2 =
      if a ∈ S then if b ∈ S then missing x a b else 0 else 0 := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb,maskedForm,insidePairs,missing]
  rw [pairMass,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  have row (a : Orb) : (∑ b, ‖maskedForm x (insidePairs S) (a,b)‖^2) =
      if a ∈ S then ∑ b ∈ S, missing x a b else 0 := by
    by_cases h : a ∈ S <;> simp only [term,h,if_true,if_false,Finset.sum_const_zero,
      Finset.sum_ite_mem,Finset.univ_inter]
  simp only [row,Finset.sum_ite_mem,Finset.univ_inter]

theorem putStep {m : ℕ} {X : Space} (hx : grade m X) (i : Orb) :
    grade (m+1) (put i X) := by
  intro B h
  rw [put_at]
  split
  · rename_i hi
    have ha := Finset.card_pos.mpr (show B.Nonempty from ⟨i,hi⟩)
    rw [hx _ (by rw [Finset.card_erase_of_mem hi];omega),mul_zero]
  · rfl

theorem topTrace (S : Finset Orb) {m : ℕ} (card : S.card = m+1) (X : Space)
    (hx : grade m X) :
    (∑ i, ‖put i X S‖^2) = ‖mask S X‖^2 := by
  have e (i : Orb) : ‖put i X S‖^2 = ‖mask S (put i X)‖^2 :=
    (mask_top S _ (by rw [card];exact putStep hx i)).symm
  simp_rw [e]
  rw [mask_trace _ _ hx,card]
  push_cast
  ring

theorem maskedShort (S : Finset Orb) (X : Space) : ‖mask S X‖^2 ≤ ‖X‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun A _ => ?_
  by_cases a : A ⊆ S
  · simp [mask,a]
  · simpa only [mask,PiLp.toLp_apply,if_neg a,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      using sq_nonneg ‖X A‖

def doublePush (S : Finset Orb) (X : Space) : PairSpace :=
  WithLp.toLp 2 fun q => put q.1 (put q.2 X) S

theorem doubleNorm (S : Finset Orb) (card : S.card = 7) (X : Space)
    (hx : grade 5 X) : ‖doublePush S X‖^2 = 2*‖mask S X‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ j, ∑ i, ‖put i (put j X) S‖^2) = _
  simp_rw [show ∀ j, (∑ i, ‖put i (put j X) S‖^2) = ‖mask S (put j X)‖^2 from
    fun j => topTrace S card _ (putStep hx j)]
  rw [mask_trace _ _ hx,card]
  norm_num

theorem topInner (x : Input) (S : Finset Orb) (X : Space) :
    ⟪maskedForm x (insidePairs S),doublePush S X⟫_ℂ =
      2 * CPair.make (CPair.polar (load x)) X S := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,CPair.make,PiLp.smul_apply,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul]
  simp only [CPair.ups,map_sum,map_smul,eval_sum,PiLp.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply]
  change put a (put b X) S * conj (if (a,b) ∈ insidePairs S then CPair.coeff (load x) a b else 0) = _
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · rw [if_pos (by simp [insidePairs,ha,hb]),CPair.polar,mul_comm]
    have ne : b ∉ S.erase a := fun e => hb (Finset.erase_subset _ _ e)
    rw [put_at,put_at,if_neg ne,mul_zero,ite_self,zero_mul,mul_zero]
  · rw [put_at,if_neg ha,zero_mul,mul_zero]

theorem topBound (x : Input) (S : Finset Orb) (card : S.card = 7) (X : Space)
    (hx : grade 5 X) :
    ‖CPair.make (CPair.polar (load x)) X S‖^2 ≤ pairMass x S * ‖mask S X‖^2 := by
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜:=ℂ) (maskedForm x (insidePairs S)) (doublePush S X)) 2
  rw [topInner,norm_mul,Complex.norm_ofNat,mul_pow,mul_pow,doubleNorm S card X hx] at b
  unfold pairMass
  linarith only [b]

end Ten
#check Ten.pairMassFormula
#print axioms Ten.pairMassFormula
#check Ten.putStep
#print axioms Ten.putStep
#check Ten.topTrace
#print axioms Ten.topTrace
#check Ten.maskedShort
#print axioms Ten.maskedShort
#check Ten.doubleNorm
#print axioms Ten.doubleNorm
#check Ten.topInner
#print axioms Ten.topInner
#check Ten.topBound
#print axioms Ten.topBound
