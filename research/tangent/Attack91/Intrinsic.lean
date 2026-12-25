import Global.Four
import Global.Triple

/-! The four largest natural occupations are defined on the original marginal.
The ordering counts multiplicities. There is no assumption of a strict spectral gap. -/
noncomputable section
namespace Attack91
open Matrix NaturalOrbitals Paper16 Purity16 CPair Fock16
open scoped ComplexOrder
set_option maxHeartbeats 4200000

theorem positive (x : Input) : (rho (tensor (load x))).PosSemidef :=
  (positive_density (tensor (load x)) 1).submatrix slot

def spectrum (x : Input) (i : Orb) : ℝ :=
  4 * (positive x).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 10).symm i)

def L₄ (x : Input) := ∑ i : Fin 4, spectrum x (DeletionFock16.first i)

theorem ordered (x : Input) : Antitone (spectrum x) := by
  intro i j ij
  exact mul_le_mul_of_nonneg_left ((positive x).isHermitian.eigenvalues₀_antitone
    (show Fin.cast (Fintype.card_fin 10).symm i ≤ Fin.cast (Fintype.card_fin 10).symm j from ij))
    (by norm_num)

/-- A unitary realizing precisely the descending eigenvalue list of the input. -/
theorem align (x : Input) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    rho (tensor (load (Cut16.move U x))) =
      diagonal (fun i => ((spectrum x i / 4 : ℝ) : ℂ)) := by
  let V : Matrix Orb Orb ℂ := (positive x).isHermitian.eigenvectorUnitary
  let a := (positive x).isHermitian.eigenvalues
  let e : Orb ≃ Orb := (finCongr (Fintype.card_fin 10).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  have ev (i : Orb) : a (e i) = spectrum x i / 4 := by
    unfold a spectrum Matrix.IsHermitian.eigenvalues e
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    change _ = 4 * (positive x).isHermitian.eigenvalues₀ ((finCongr (Fintype.card_fin 10).symm) i) / 4
    ring
  let U := Vᴴ.submatrix e id
  have hv : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (positive x).isHermitian.eigenvectorUnitary.2
  have hu : Unitary16.Unitary U := by
    have hh : Uᴴ * U = 1 := by
      unfold U
      rw [conjTranspose_submatrix, conjTranspose_conjTranspose,submatrix_mul_equiv,hv]
      rfl
    intro i j
    rw [← Matrix.one_apply (α:=ℂ), ← hh]
    rfl
  refine ⟨U,hu,?_⟩
  rw [Cut16.transform, covariance _ hu]
  have diag : Vᴴ * rho (tensor (load x)) * V = diagonal (fun i => (a i : ℂ)) :=
    (positive x).isHermitian.star_mul_self_mul_eq_diagonal
  unfold U
  rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
  change Vᴴ.submatrix e (Equiv.refl Orb) *
    (rho (tensor (load x))).submatrix (Equiv.refl Orb) (Equiv.refl Orb) *
      V.submatrix (Equiv.refl Orb) e = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv,diag,submatrix_diagonal_equiv]
  simp only [Function.comp_def,ev]

theorem frame (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    let y := load (Cut16.move U x)
    grade 4 y ∧ ‖y‖^2 = 1 ∧ occ y = spectrum x ∧ Antitone (occ y) ∧
      (∑ i, occ y i) = 4 ∧ (∑ i, occ y i ^ 2) = 16 * P₁ x ∧
      wt (coeff y) = Geom16.W (load x) ∧ Diagonal y ∧ FourCut.occupation y = L₄ x := by
  obtain ⟨U,hu,diag⟩ := align x
  let a := Cut16.move U x
  let y := load a
  have un : ∑ i, ‖a i‖^2 = 1 := (Cut16.norm_preserved U hu x).trans unit
  have n : ‖y‖^2 = 1 := (load_norm a).trans un
  have e : NaturalOrbitals.t a = occ y := by
    funext i
    rw [t_eq,occ_diagonal _ (load_grade a)]
  have l : occ y = spectrum x := by
    rw [←e]
    funext i
    unfold t a
    rw [diag,diagonal_apply_eq,Complex.ofReal_re]
    ring
  refine ⟨U,hu,load_grade _,n,l,l.symm ▸ ordered x,?_,?_,?_,?_,?_⟩
  · rw [←e]
    exact t_sum _ un
  · rw [←e,t_sq _ _ diag,(Cut16.unchanged U hu x).1]
  · rw [weight,fock_purity y (load_grade a) n,Paper16.identity x unit]
    obtain ⟨u,v⟩ := Cut16.unchanged U hu x
    change 2-32*P₁ (Cut16.move U x)+36*P₂ (Cut16.move U x) = _
    rw [u,v]
  · intro i j hij
    change rho (tensor (load (Cut16.move U x))) i j = _
    rw [diag,diagonal_apply_ne _ hij]
  · change FourCut.occupation y = _
    rw [FourCut.occupation,l,L₄]

theorem score (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x = 58 + 27 * Geom16.W (load x) := by
  linarith only [Paper16.identity x unit,p]

theorem threshold (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    91 ≤ 972 * P₂ x ↔ 11/9 ≤ Geom16.W (load x) := by
  rw [score x unit p]
  constructor <;> intro h <;> linarith only [h]

end Attack91
#print axioms Attack91.positive
#print axioms Attack91.ordered
#print axioms Attack91.align
#print axioms Attack91.frame
#print axioms Attack91.score
#print axioms Attack91.threshold
