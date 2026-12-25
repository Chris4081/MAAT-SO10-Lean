import Ten.Triple

/- Preserve the contraction discarded in the seven-dimensional bound.
   Its dual vector has one phase common to all seven entries, fixed by
   the same stationary Euler equation as the four-form coefficients. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (phase phase_step)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

def dualRow (x : Input) (S : Finset Orb) : V Orb :=
  WithLp.toLp 2 fun i => conj (put i (CPair.make (CPair.polar (load x)) (load x)) S)

theorem dualRowNorm (x : Input) (S : Finset Orb) (card : S.card = 7) :
    ‖dualRow x S‖^2 = ‖mask S (CPair.make (CPair.polar (load x)) (load x))‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← topTrace S card _ (elGrade x)]
  simp only [dualRow,PiLp.toLp_apply,Complex.norm_conj]

theorem dualRowPhase (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) (i : Orb) :
    conj (phase Aᶜ) * dualRow x Aᶜ i =
      ((W x - (1-k/9)*(occSum x (insert i A)-56/27) : ℝ) : ℂ) * take i (load x) A := by
  let y := CPair.make (CPair.polar (load x)) (load x)
  change conj (phase Aᶜ) * conj (put i y Aᶜ) = _
  rw [put_at,take_at]
  by_cases hi : i ∈ A
  · simp [hi]
  have hc : i ∈ Aᶜ := Finset.mem_compl.mpr hi
  have cmp : (insert i A)ᶜ = Aᶜ.erase i := by
    ext z
    simp
  have cmp' : (Aᶜ.erase i)ᶜ = insert i A := by rw [←cmp,compl_compl]
  have phaseEq := phase_step (Aᶜ.erase i) i (Finset.notMem_erase i _)
  rw [Finset.insert_erase hc,sg_erase,cmp',sg_self] at phaseEq
  have rhs := elCoordinate x n p dg k s (insert i A)
  rw [cmp] at rhs
  rw [if_pos hc,if_neg hi,←map_mul,←mul_assoc,phaseEq,
    mul_right_comm (phase (Aᶜ.erase i)) _ (y (Aᶜ.erase i))]
  unfold y
  rw [rhs,map_mul,map_mul,sg_conj,Complex.conj_ofReal,starRingEnd_self_apply,mul_assoc]
  ring

theorem createRetain (S : Finset Orb) (v : V Orb) (X : Space) :
    ‖mask S (create v X)‖^2 + ‖lower v (mask S X)‖^2 ≤ ‖v‖^2 * ‖mask S X‖^2 := by
  have keep : mask S (create v X) = mask S (create v (mask S X)) := by
    ext B : 1
    by_cases h : B ⊆ S
    · simp only [mask,PiLp.toLp_apply,if_pos h,create,LinearMap.sum_apply,LinearMap.smul_apply,
        eval_sum,PiLp.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [put_at,put_at]
      simp only [PiLp.toLp_apply,if_pos ((Finset.erase_subset _ _).trans h)]
    · simp [mask,h]
  rw [keep,←pyth]
  exact add_le_add (maskedShort S (create v (mask S X))) le_rfl

theorem sevenGap (x : Input) (S : Finset Orb) (card : S.card = 7) :
    (‖dualRow x S‖^2)^2 + pairMass x S * ‖lower (dualRow x S) (mask S (load x))‖^2 ≤
      pairMass x S * (‖dualRow x S‖^2 * ‖mask S (load x)‖^2) := by
  let y := CPair.make (CPair.polar (load x)) (load x)
  let v := dualRow x S
  have nn : 0 ≤ pairMass x S := div_nonneg (sq_nonneg _) (by norm_num)
  have eval : create v y S = (‖v‖^2 : ℝ) := by
    rw [dualRowNorm x S card,← topTrace S card y (elGrade x)]
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
      smul_eq_mul,v,dualRow,PiLp.toLp_apply,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul',Complex.ofReal_pow]
  have gr : grade 5 (create v (load x)) := by
    intro A a
    have d (i : Orb) := putStep (load_grade x) i A a
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,d,
      smul_zero,Finset.sum_const_zero]
  have cap := topBound x S card _ gr
  rw [←createPair,show CPair.make (CPair.polar (load x)) (load x) = y from rfl,eval,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at cap
  have f := mul_le_mul_of_nonneg_left (createRetain S v (load x)) nn
  unfold v at cap f
  linarith only [cap,f]

theorem sevenTight (x : Input) (S : Finset Orb) (card : S.card = 7)
    (pm : 0 < pairMass x S)
    (tight : ‖dualRow x S‖^2 = pairMass x S * ‖mask S (load x)‖^2) :
    lower (dualRow x S) (mask S (load x)) = 0 := by
  have f := sevenGap x S card
  rw [tight] at f
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (le_of_mul_le_mul_left (by linarith only [f]) pm) (sq_nonneg _)

end Ten
#check Ten.dualRowNorm
#print axioms Ten.dualRowNorm
#check Ten.dualRowPhase
#print axioms Ten.dualRowPhase
#check Ten.createRetain
#print axioms Ten.createRetain
#check Ten.sevenGap
#print axioms Ten.sevenGap
#check Ten.sevenTight
#print axioms Ten.sevenTight
