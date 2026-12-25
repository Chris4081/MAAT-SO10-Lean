import Ten.SevenBound

/- The dualizing vector lies in the same seven-orbital subspace.
   A single contraction bound controls all four-sets containing a triple. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (phase_norm)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem createPair (v : V Orb) (z : CPair.Form) (X : Space) :
    create v (CPair.make z X) = CPair.make z (create v X) := by
  have swap (a : Orb) (Y : Space) : create v (put a Y) = -put a (create v Y) := by
    simpa only [DeletionFock16.create_axis] using Fock16.skew v (DeletionFock16.axis a) Y
  have d (a b : Orb) : create v (put a (put b X)) = put a (put b (create v X)) := by
    rw [swap,swap,map_neg,neg_neg]
  simp only [CPair.make,CPair.ups,map_sum,map_smul,d]

theorem createMasked (S : Finset Orb) (v : V Orb) (X : Space) :
    ‖mask S (create v X)‖^2 ≤ ‖v‖^2 * ‖mask S X‖^2 := by
  have keep : mask S (create v X) = mask S (create v (mask S X)) := by
    ext B : 1
    by_cases h : B ⊆ S
    · simp only [mask,PiLp.toLp_apply,if_pos h,create,LinearMap.sum_apply,LinearMap.smul_apply,
        eval_sum,PiLp.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [put_at,put_at]
      simp only [PiLp.toLp_apply,if_pos ((Finset.erase_subset _ _).trans h)]
    · simp [mask,h]
  rw [keep,←mul_pow]
  exact (maskedShort S _).trans (pow_le_pow_left₀ (norm_nonneg _) (Fock16.bound v _ ) 2)

theorem sevenBound (x : Input) (S : Finset Orb) (card : S.card = 7) :
    ‖mask S (CPair.make (CPair.polar (load x)) (load x))‖^2 ≤
      pairMass x S * ‖mask S (load x)‖^2 := by
  let y := CPair.make (CPair.polar (load x)) (load x)
  let v : V Orb := WithLp.toLp 2 fun i => conj (put i y S)
  have nn : 0 ≤ pairMass x S := div_nonneg (sq_nonneg _) (by norm_num)
  have vn : ‖v‖^2 = ‖mask S y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,← topTrace S card y (elGrade x)]
    simp only [v,PiLp.toLp_apply,Complex.norm_conj]
  have eval : create v y S = (‖v‖^2 : ℝ) := by
    rw [vn,← topTrace S card y (elGrade x)]
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
      smul_eq_mul,v,PiLp.toLp_apply,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul',Complex.ofReal_pow]
  have gr : grade 5 (create v (load x)) := by
    intro A a
    have d (i : Orb) := putStep (load_grade x) i A a
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,d,
      smul_zero,Finset.sum_const_zero]
  have cap := (topBound x S card _ gr).trans
    (mul_le_mul_of_nonneg_left (createMasked S v (load x)) nn)
  rw [←createPair,show CPair.make (CPair.polar (load x)) (load x) = y from rfl,eval,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at cap
  change ‖mask S y‖^2 ≤ _
  rw [←vn]
  rcases (sq_nonneg ‖v‖).eq_or_lt with z|pos
  · rw [←z]
    exact mul_nonneg nn (sq_nonneg _)
  apply le_of_mul_le_mul_left _ pos
  linarith only [cap]

theorem tripleBound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (A : Finset Orb) (a : A.card = 3) :
    (∑ B : Finset Orb, if A ⊆ B then
       (W x - (1-k/9)*(occSum x B - 56/27))^2*‖load x B‖^2 else 0) ≤
      pairMass x Aᶜ * (∑ B : Finset Orb, if Disjoint B A then ‖load x B‖^2 else 0) := by
  let y := CPair.make (CPair.polar (load x)) (load x)
  let e : Finset Orb ≃ Finset Orb := ⟨fun B => Bᶜ,fun B => Bᶜ,compl_compl,compl_compl⟩
  have card : Aᶜ.card = 7 := by rw [Finset.card_compl,a];decide
  have top : (∑ B : Finset Orb, if A ⊆ B then
       (W x - (1-k/9)*(occSum x B - 56/27))^2*‖load x B‖^2 else 0) =
        ‖mask Aᶜ y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,← e.sum_comp (fun B => ‖mask Aᶜ y B‖^2)]
    refine Finset.sum_congr rfl fun B _ => ?_
    have f : ‖y Bᶜ‖^2 =
        (W x - (1-k/9)*(occSum x B - 56/27))^2*‖load x B‖^2 := by
      have z := congrArg (fun c : ℂ => ‖c‖^2) (elCoordinate x n p dg k s B)
      simpa only [norm_mul,phase_norm,one_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
        sq_abs,Complex.norm_conj] using z
    have h : Bᶜ ⊆ Aᶜ ↔ A ⊆ B := by change Bᶜ ≤ Aᶜ ↔ A ≤ B; exact compl_le_compl_iff_le
    change _ = ‖mask Aᶜ y Bᶜ‖^2
    rw [←f]
    by_cases ab : A ⊆ B <;> simp [mask,h,ab]
  have bottom : (∑ B : Finset Orb, if Disjoint B A then ‖load x B‖^2 else 0) =
      ‖mask Aᶜ (load x)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun B _ => ?_
    have h : B ⊆ Aᶜ ↔ Disjoint B A := by simp [Finset.subset_iff,Finset.disjoint_left]
    by_cases d : Disjoint B A <;> simp [mask,h,d]
  rw [top,bottom]
  exact sevenBound x _ card

end Ten
#check Ten.createPair
#print axioms Ten.createPair
#check Ten.createMasked
#print axioms Ten.createMasked
#check Ten.sevenBound
#print axioms Ten.sevenBound
#check Ten.tripleBound
#print axioms Ten.tripleBound
