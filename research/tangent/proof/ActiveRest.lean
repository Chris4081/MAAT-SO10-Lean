import DualRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- A nonzero pivot with at least the mean Euler weight exists without
    dividing by any individual amplitude. -/
theorem pick (x : Input) (n : N x = 1) (dg : Diag x) (k : ℝ) :
    ∃ j, W x ≤ bladeWeight x k j ∧ 0 < ‖x j‖^2 := by
  let f (A : Finset Orb) := ((1-k/9)*(occSum x A-56/27))*‖load x A‖^2
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have zero : ∑ A, f A = 0 := by
    simp only [f,mul_assoc,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,mean,total]
    ring
  by_contra! h
  have pos (A : Finset Orb) (ha : 0 < ‖load x A‖^2) : 0 < f A := by
    have hc : A.card = 4 := by
      by_contra hh
      rw [load_grade _ A hh,norm_zero] at ha
      norm_num at ha
    rw [load_at _ ⟨A,hc⟩] at ha
    have hp := lt_of_not_ge (fun he => (h (numbering.symm ⟨A,hc⟩) he).not_gt ha)
    rw [bladeWeight,Equiv.apply_symm_apply] at hp
    unfold f
    rw [load_at _ ⟨A,hc⟩]
    exact mul_pos (by linarith only [hp]) ha
  have nz : ∃ A, 0 < ‖load x A‖^2 := by
    by_contra! h0
    have e := Finset.sum_nonpos (s:=Finset.univ) fun A _ => h0 A
    linarith only [e,total]
  obtain ⟨A,hA⟩ := nz
  have hp : 0 < ∑ B, f B := by
    refine Finset.sum_pos' (fun B _ => ?_) ⟨A,Finset.mem_univ _,pos A hA⟩
    rcases (sq_nonneg ‖load x B‖).eq_or_lt with hB|hB
    · simp [f,←hB]
    exact (pos B hB).le
  exact hp.ne' zero

/-- A separating quadratic form is explicit whenever the active test fails. -/
theorem witness (x : Input) (j : Fin 210) (bad : square x j ∉ plane x j) :
    defect x j ∈ (plane (lowPart x j) j)ᗮ ∧
    ⟪defect x j, square x j⟫_ℂ = (↑‖defect x j‖:ℂ)^2 ∧ 0 < ‖defect x j‖^2 := by
  have he : defect x j ≠ 0 := by
    intro h
    exact bad (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  have ho : defect x j ∈ (plane x j)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have g := (Submodule.mem_orthogonal' _ _).mp ho _
    ((plane x j).starProjection_apply_mem (square x j))
  refine ⟨by rw [low_plane];exact ho,?_,sq_pos_of_pos (norm_pos_iff.mpr he)⟩
  have a : ⟪defect x j,defect x j⟫_ℂ = ⟪defect x j,square x j⟫_ℂ := by
    conv => lhs; rhs; unfold defect
    rw [inner_sub_right,g,sub_zero]
  rw [←a,inner_self_eq_norm_sq_to_K]
  rfl

end Rest
#check Rest.pick
#print axioms Rest.pick
#check Rest.witness
#print axioms Rest.witness
