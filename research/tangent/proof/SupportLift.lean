import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open Finset
open Rest
theorem cover_large (x : Input) (n : N x = 1) (w : 1 < W x) : Covered x := by
  intro i
  by_contra! empty
  have z : t x i = 0 := by
    rw [t,CPair.occ_sum]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases ha : i ∈ A
    · have h0 : load x A = 0 := by by_contra ne;exact empty A ne ha
      simp [h0]
    simp [ha]
  have h := floor_ceiling x n i
  rw [z] at h
  linarith only [h,w]

theorem paired_large (x : Input) (n : N x = 1) (w : 1 < W x)
    (l : ¬ Meet x 1) : ∃ f, ToPair.paired x f := by
  have ev : EvenSupport x := by
    intro X Y a b
    have d : (X ∩ Y).card ≠ 1 := fun v => l ⟨X,Y,a,b,v⟩
    have e : (X ∩ Y).card ≠ 3 := fun v => w.not_ge (norm_cap x n l ⟨X,Y,a,b,v⟩)
    have c : (X ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
      (Single.four x _ ((Single.on _ _).mpr a)).le
    omega
  have cov := cover_large x n w
  exact RestPair.permute x cov (twins x cov ev)

-- The transition argument of ToPair.diagonal before specializing the moment.
open NaturalOrbitals (slot)

/-- Paired support forces every single-orbital transition to be diagonal. -/
theorem trace_pair (x : Input) (f : Equiv.Perm Orb) (hp : ToPair.paired x f)
    : (∑ i, t x i ^ 2) = S x := by
  let g (i j : Orb) := ‖T x (slot i) (slot j)‖^2
  have sum : (∑ i, ∑ j, g i j) = S x := by
    rw [s_trace]
    unfold g
    rw [← slot.sum_comp (fun i => ∑ j, ‖T x i j‖^2)]
    exact sum_congr rfl fun i _ => slot.sum_comp (fun j => ‖T x (slot i) j‖^2)
  have diag (i : Orb) : g i i = t x i ^ 2 := by
    change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => i)‖^2 = _
    rw [CPair.contraction_entry (load x) (load_grade _) i i,inner_self_eq_norm_sq_to_K]
    change ‖(‖take i (load x)‖:ℂ)^2‖^2 = (‖take i (load x)‖^2)^2
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have off (i j : Orb) (ne : i ≠ j) : g i j = 0 := by
    change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => j)‖^2 = 0
    rw [CPair.contraction_entry (load x) (load_grade _) i j]
    suffices h : ⟪take j (load x),take i (load x)⟫_ℂ = 0 by simp [h]
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun s _ => ?_
    rw [take_at,take_at]
    by_cases a : i ∈ s
    · simp [a]
    by_cases b : j ∈ s
    · simp [b]
    by_cases hi : load x (insert i s) = 0
    · simp [a,hi]
    by_cases hj : load x (insert j s) = 0
    · simp [b,hj]
    exact (ne (ToPair.separated x f hp i j s a hi hj)).elim
  have row (i : Orb) : ∑ j, g i j = t x i ^ 2 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => off i j ne.symm),diag]
  simp_rw [row] at sum
  exact sum

end BasisF
#check BasisF.cover_large
#print axioms BasisF.cover_large
#check BasisF.paired_large
#print axioms BasisF.paired_large
#check BasisF.trace_pair
#print axioms BasisF.trace_pair
