import FermionGeometry.Fock16
noncomputable section
namespace Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3700000
variable {ι : Type} [Fintype ι]

def grade (k : ℕ) (x : H ι) := ∀ s : Finset ι, s.card ≠ k → x s = 0

def part (k : ℕ) (x : H ι) : H ι := WithLp.toLp 2 fun s =>
  if s.card = k then x s else 0

theorem grade_part (k : ℕ) (x : H ι) : grade k (part k x) := by
  intro s h
  change (if s.card = k then x s else 0) = 0
  exact if_neg h

theorem norm_part (k : ℕ) (x : H ι) : ‖part k x‖^2 ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun s _ => ?_
  change ‖if s.card = k then x s else 0‖^2 ≤ _
  split
  · exact le_rfl
  · simp

theorem eval_sum {κ : Type} [Fintype κ] (y : κ → H ι) (s : Finset ι) :
    (∑ i, y i) s = ∑ i, y i s := by
  exact map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Finset ι => ℂ) s) y Finset.univ

variable [LinearOrder ι]
theorem part_c (k : ℕ) (u : V ι) (x : H ι) :
    part (k+1) (create u x) = create u (part k x) := by
  ext s : 1
  change (if s.card = k+1 then (create u x) s else 0) = _
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,
    PiLp.smul_apply,put_at,smul_eq_mul]
  conv_lhs => rhs; rw [← Finset.sum_const_zero (s:=Finset.univ (α:=ι)) (M:=ℂ)]
  rw [← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · rw [if_pos h,if_pos h]
    change _ = _ * (_ * (if (s.erase i).card = k then x (s.erase i) else 0))
    have iff' : (s.erase i).card = k ↔ s.card = k+1 := by
      have := Finset.card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
      rw [Finset.card_erase_of_mem h];omega
    simp only [iff']
    split <;> simp
  · simp [h]

theorem trace_take {k : ℕ} (x : H ι) (hx : grade k x) :
    ∑ i, ‖take i x‖^2 = (k:ℝ)*‖x‖^2 := by
  have count : ∑ i, put i (take i x) = (k:ℂ) • x := by
    ext s : 1
    rw [eval_sum,PiLp.smul_apply,smul_eq_mul]
    simp only [put_take_at,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    by_cases h : s.card = k
    · rw [h]
    · rw [hx s h,mul_zero,mul_zero]
  have id := congrArg (fun y => ⟪y,x⟫_ℂ) count
  dsimp only at id
  simp only [sum_inner,adj,inner_smul_left,inner_self_eq_norm_sq_to_K,
    map_natCast] at id
  change (∑ i, (↑‖take i x‖ : ℂ)^2) = (k:ℂ)*(↑‖x‖:ℂ)^2 at id
  exact_mod_cast id

theorem trace_basis {κ : Type} [Fintype κ] {k : ℕ} (x : H ι) (hx : grade k x)
    (B : OrthonormalBasis κ ℂ (V ι)) :
    ∑ i, ‖create (B i) x‖^2 = ((Fintype.card ι:ℝ)-k)*‖x‖^2 := by
  let L : V ι →ₗ[ℂ] H ι := C.flip x
  let D := stdOrthonormalBasis ℂ (H ι)
  have aux {μ : Type} [Fintype μ] (A : OrthonormalBasis μ ℂ (V ι)) :
      ∑ i, ‖L (A i)‖^2 = ∑ i, ‖LinearMap.adjoint L (D i)‖^2 := by
    simp_rw [← D.sum_sq_norm_inner_right, ← LinearMap.adjoint_inner_left]
    rw [Finset.sum_comm]
    simp_rw [A.sum_sq_norm_inner_left]
  change ∑ i, ‖L (B i)‖^2 = _
  rw [aux B,← aux (EuclideanSpace.basisFun ι ℂ)]
  have ds (i : ι) : L (EuclideanSpace.basisFun ι ℂ i) = put i x := by
    change create _ x = _
    simp [create,EuclideanSpace.single_apply,ite_smul]
  simp_rw [ds]
  have p (i : ι) : ‖put i x‖^2 + ‖take i x‖^2 = ‖x‖^2 := by
    rw [← ds]
    have h := pyth (EuclideanSpace.basisFun ι ℂ i) x
    rw [(EuclideanSpace.basisFun ι ℂ).orthonormal.1 i] at h
    simpa [lower,EuclideanSpace.single_apply,ite_smul] using h
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => p i)
  rw [Finset.sum_add_distrib,trace_take x hx,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at q
  linarith only [q]

end Fock16
