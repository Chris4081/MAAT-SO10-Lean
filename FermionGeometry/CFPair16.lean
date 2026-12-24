import FermionGeometry.CFCore16
noncomputable section
namespace CF16
set_option maxHeartbeats 8500000
variable {U H K : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def volume (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    (Q : U →ₗ[ℂ] U →ₗ[ℂ] H) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) (B : Fin 4 → U) :=
    T (Q (B 0) (B 1)) (C (B 2) (B 3)) + T (Q (B 2) (B 3)) (C (B 0) (B 1)) -
    T (Q (B 0) (B 2)) (C (B 1) (B 3)) - T (Q (B 1) (B 3)) (C (B 0) (B 2)) +
    T (Q (B 0) (B 3)) (C (B 1) (B 2)) + T (Q (B 1) (B 2)) (C (B 0) (B 3))

private def stdDec : DecidableEq (Fin 4) := inferInstance

set_option linter.unusedSimpArgs false in
def volAlt (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    {Q : U →ₗ[ℂ] U →ₗ[ℂ] H} {C : U →ₗ[ℂ] U →ₗ[ℂ] K}
    (hQ : skew Q) (hC : skew C) : AlternatingMap ℂ U ℂ (Fin 4) where
  toFun := volume T Q C
  map_update_add' := by
    intro inst B i x y
    have eq : inst = stdDec := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp [volume, stdDec] <;> ring
  map_update_smul' := by
    intro inst B i c x
    have eq : inst = stdDec := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp [volume, stdDec] <;> ring
  map_eq_zero_of_eq' := by
    intro B i j he ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | skip
    all_goals unfold volume
    all_goals
      first
      | change B 0 = B 1 at he
      | change B 0 = B 2 at he
      | change B 0 = B 3 at he
      | change B 1 = B 0 at he
      | change B 1 = B 2 at he
      | change B 1 = B 3 at he
      | change B 2 = B 0 at he
      | change B 2 = B 1 at he
      | change B 2 = B 3 at he
      | change B 3 = B 0 at he
      | change B 3 = B 1 at he
      | change B 3 = B 2 at he
    all_goals rw [he]
    all_goals
      simp only [diag hQ,diag hC,
        hQ (B 1) (B 0),hQ (B 2) (B 0),hQ (B 2) (B 1),
        hQ (B 3) (B 0),hQ (B 3) (B 1),hQ (B 3) (B 2),
        hC (B 1) (B 0),hC (B 2) (B 0),hC (B 2) (B 1),
        hC (B 3) (B 0),hC (B 3) (B 1),hC (B 3) (B 2),
        map_neg,map_zero,LinearMap.neg_apply,LinearMap.zero_apply]
      ring

theorem volume_inv (T : H →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    {Q : U →ₗ[ℂ] U →ₗ[ℂ] H} {C : U →ₗ[ℂ] U →ₗ[ℂ] K}
    (hQ : skew Q) (hC : skew C) (B D : Basis4 U) :
    ‖volume T Q C B‖ = ‖volume T Q C D‖ := by
  let V := volAlt T hQ hC
  have h : V B = V D * D.toBasis.det B :=
    congrArg (fun R : AlternatingMap ℂ U ℂ (Fin 4) => R B) (V.eq_smul_basis_det D.toBasis)
  change ‖V B‖ = ‖V D‖
  rw [h,norm_mul,D.det_to_matrix_orthonormalBasis,mul_one]

end CF16
