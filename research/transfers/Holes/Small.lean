import Holes.Invariant
/-! Reduction to four particles. The cases of three or fewer particles
    use the actual Fock amplitudes, including vacua and one-particle states. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem take_grade {n : ℕ} (x : H ι) (hx : grade (n+1) x) (i : ι) :
    grade n (take i x) := by
  intro s ne
  rw [take_at]
  split
  · rfl
  · rename_i h
    rw [hx _ (by rw [Finset.card_insert_of_notMem h];omega),mul_zero]

theorem take_vac (x : H ι) (hx : grade 0 x) (i : ι) : take i x = 0 := by
  ext s : 1
  rw [take_at]
  split
  · rfl
  · rename_i h
    rw [hx _ (by rw [Finset.card_insert_of_notMem h];omega),mul_zero]
    rfl

omit [LinearOrder ι] in
theorem inner_vac (x y : H ι) (hx : grade 0 x) :
    ⟪x,y⟫_ℂ = conj (x ∅) * y ∅ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · simp [RCLike.inner_apply,mul_comm]
  · intro s _ h
    rw [hx s (by simpa using h),inner_zero_left]

theorem inner_trace {n : ℕ} (x y : H ι) (hy : grade n y) :
    ∑ i, ⟪take i x,take i y⟫_ℂ = (n:ℂ)*⟪x,y⟫_ℂ := by
  simp_rw [take_adj, ←inner_sum,count y hy,inner_smul_right]

theorem gram_flip {α β : Type} [Fintype α] [Fintype β] (a : α → β → ℂ) :
    (∑ i, ∑ j, ‖∑ k, conj (a i k) * a j k‖^2) =
     ∑ k, ∑ l, ‖∑ i, conj (a i k) * a i l‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self,map_sum,map_mul,starRingEnd_self_apply,
    Finset.sum_mul,Finset.mul_sum]
  have swap (f : α → α → β → β → ℂ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have e := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun a : α × α => fun b : β × β => f a.1 a.2 b.1 b.2)
    simpa only [Fintype.sum_prod_type] using e
  rw [swap]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem zero_case (x : H ι) (hx : grade 0 x) : residual 0 x = 0 := by
  simp [residual,count2,delta,Q,S,one,two,take_vac x hx]

theorem one_case (x : H ι) (hx : grade 1 x) (hu : ‖x‖^2 = 1) :
    residual 1 x = 0 := by
  have t := trace_take x hx
  have e (i j : ι) : ‖one x i j‖^2 = ‖take i x‖^2 * ‖take j x‖^2 := by
    have d (k : ι) : ‖take k x‖^2 = ‖take k x ∅‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) ?_
      intro s _ h
      rw [take_grade x hx k s (by simpa using h)]
      simp
    rw [one,inner_vac _ _ (take_grade x hx i),norm_mul,mul_pow, RCLike.norm_conj,d i,d j]
  have s : S x = 1 := by
    simp only [S,e,← Finset.mul_sum,← Finset.sum_mul,t,hu]
    norm_num
  have u (i j : ι) : take j (take i x) = 0 := take_vac _ (take_grade x hx i) j
  simp [residual,count2,delta,s,Q,two,u]

theorem two_case (x : H ι) (hx : grade 2 x) (hu : ‖x‖^2 = 1) :
    residual 2 x = 0 := by
  have h (i j : ι) : grade 0 (take j (take i x)) := take_grade _ (take_grade x hx i) j
  have d (i j : ι) : ‖take j (take i x)‖^2 = ‖take j (take i x) ∅‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) ?_
    intro s _ ne
    rw [h i j s (by simpa using ne)]
    simp
  have e (i j k l : ι) : ‖two x i j k l‖^2 = ‖take j (take i x)‖^2 * ‖take l (take k x)‖^2 := by
    rw [two,inner_vac _ _ (h i j),norm_mul,mul_pow,RCLike.norm_conj,d i j,d k l]
  have t : ∑ i, ∑ j, ‖take j (take i x)‖^2 = 2 := by
    simp_rw [trace_take _ (take_grade x hx _)]
    rw [← Finset.mul_sum,trace_take x hx,hu]
    norm_num
  have q : Q x = 1 := by
    simp only [Q,e,← Finset.mul_sum,← Finset.sum_mul,t]
    norm_num
  norm_num [residual,count2,q]

theorem three_case (x : H ι) (hx : grade 3 x) :
    residual 3 x = 0 := by
  let a (p : ι × ι) (i : ι) := take p.2 (take p.1 (take i x)) ∅
  have h (i j k : ι) : grade 0 (take k (take j (take i x))) :=
    take_grade _ (take_grade _ (take_grade x hx i) j) k
  have b (i j k : ι) : take k (take j (take i x)) ∅ = a (i,j) k := by
    rw [take_take k j,take_take k i,map_neg,neg_neg]
  have b2 (i j k l : ι) : two x i j k l = ∑ u, conj (a (i,j) u) * a (k,l) u := by
    have e := inner_trace (take j (take i x)) _ (take_grade _ (take_grade x hx k) l)
    simp only [Nat.cast_one,one_mul] at e
    unfold two
    rw [← e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_vac _ _ (h i j u),b,b]
  have b1 (i k : ι) :
      ∑ p : ι × ι, conj (a p i) * a p k = 2 * one x i k := by
    rw [Fintype.sum_prod_type]
    have t (r s : ι) : conj (a (r,s) i) * a (r,s) k =
        ⟪take s (take r (take i x)),take s (take r (take k x))⟫_ℂ :=
      (inner_vac _ _ (h i r s)).symm
    simp_rw [t,inner_trace _ _ (take_grade _ (take_grade x hx k) _),Nat.cast_one,one_mul]
    rw [inner_trace _ _ (take_grade x hx k),one]
    norm_num
  have g := gram_flip a
  simp_rw [b1,norm_mul,mul_pow] at g
  simp only [Fintype.sum_prod_type,← b2] at g
  have q : Q x = S x := by
    rw [Q,g]
    simp only [← Finset.mul_sum]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num,S]
    ring
  norm_num [residual,count2,q,delta]

theorem small {n : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (h : n ≤ 3) : residual n x = 0 := by
  interval_cases n
  · exact zero_case _ hx
  · exact one_case _ hx hu
  · exact two_case _ hx hu
  · exact three_case _ hx

theorem small_side {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) (h : min n m ≤ 3) : residual n x = 0 := by
  rcases min_le_iff.mp h with e|e
  · exact small _ hx hu e
  · rw [← dual_residual x hx hu dim]
    exact small _ (dual_grade _ hx dim) (dual_unit _ hu) e

#print axioms small_side
end ParticleHole
