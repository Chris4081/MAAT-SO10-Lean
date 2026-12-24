import Global.Square
import Global.Std
import ProjectionCompatibility.Completion

/-! A skew two-form with scalar Hermitian square can be rotated into
    equal consecutive blocks. The corresponding complex four-form rotates
    with the same unitary, including all signs and the global scalar. -/
noncomputable section
namespace YangOrbit
open Matrix Purity16 CPair Paper16
open scoped ComplexConjugate
set_option maxHeartbeats 3600000

abbrev R := FullPf.Rows 5

def labels : R ≃ Orb where
  toFun := fun p => ⟨2 * p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩
  invFun := fun i => (⟨i.val / 2,by omega⟩,decide (i.val % 2 = 1))
  left_inv := by rintro ⟨i,b⟩; fin_cases i <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem standard_entry :
    (Matrix.of std).submatrix labels labels =
      FullPf.blocks (K:=ℂ) (fun _ : Fin 5 => 3/5) := by
  have lab : ∀ i j : R, (labels i, labels j) ∈ edges ↔
      i.1 = j.1 ∧ i.2 = false ∧ j.2 = true := by decide +kernel
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [submatrix_apply,of_apply,std,FullPf.block_entry]
  cases b <;> cases c <;> simp [lab,eq_comm,neg_div]

theorem standard_alt : Alt std := by
  have h : (Matrix.of std).submatrix labels labels =
      FullPf.blocks (K:=ℂ) (fun _ : Fin 5 => 3/5) := standard_entry
  have s := FullPf.model_skew (fun _ : Fin 5 => 3/5) (1 : Matrix R R ℂ)
  change (FullPf.blocks _ )ᵀ = -FullPf.blocks (K:=ℂ) (fun _ : Fin 5 => 3/5) at s
  rw [← h] at s
  intro i j
  obtain ⟨a,rfl⟩ := labels.surjective i
  obtain ⟨b,rfl⟩ := labels.surjective j
  exact congrArg (fun M => M b a) s

theorem strengths {A V : Matrix R R ℂ} {d : Fin 5 → ℝ}
    (unit : Vᴴ * V = 1) (eq : Vᴴ * A * Vᴴᵀ = FullPf.blocks d)
    (norm : A * Aᴴ = (9/25 : ℂ) • (1 : Matrix R R ℂ))
    (nonneg : ∀ i, 0 ≤ d i) : d = fun _ => 3/5 := by
  have orth : Vᴴᵀ * (Vᴴᵀ)ᴴ = 1 := by
    rw [show (Vᴴᵀ)ᴴ = Vᵀ from by change (Vᴴᴴ)ᵀ = Vᵀ; rw [conjTranspose_conjTranspose],
      ← transpose_mul,Matrix.mul_eq_one_comm.mp unit,transpose_one]
  have diag := FullPf.block_sq (K:=ℂ) d
  rw [← eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (Vᴴ * A),orth,Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ A,norm,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,unit] at diag
  funext i
  have at_i := congrArg (fun M : Matrix R R ℂ => M (i,false) (i,false)) diag
  simp at at_i
  have r : 9/25 = d i ^ 2 := by apply Complex.ofReal_injective; push_cast; exact at_i
  nlinarith only [r,nonneg i]

theorem turn_matrix (U W : Matrix Orb Orb ℂ) :
    Matrix.of (turn U W) = U * W * Uᵀ := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [of_apply,turn,Matrix.mul_apply,transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem rotate (w : Form) (hw : Alt w)
    (norm : ∀ i j, ∑ k, w i k * conj (w j k) = if i=j then (9:ℂ)/25 else 0) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧ turn U w = std := by
  let W : Matrix Orb Orb ℂ := Matrix.of w
  let A := W.submatrix labels labels
  have skew : Aᵀ = -A := by
    ext i j
    exact hw _ _
  have gram : W * Wᴴ = (9/25 : ℂ) • (1 : Matrix Orb Orb ℂ) := by
    ext i j
    rw [Matrix.mul_apply,smul_apply,Matrix.one_apply]
    simpa [W,smul_eq_mul] using norm i j
  have ga : A * Aᴴ = (9/25 : ℂ) • (1 : Matrix R R ℂ) := by
    unfold A
    rw [conjTranspose_submatrix,submatrix_mul_equiv,gram]
    change (9/25 : ℂ) • ((1 : Matrix Orb Orb ℂ).submatrix labels labels) = _
    rw [submatrix_one_equiv]
  obtain ⟨d,V,nd,unit,_,eq⟩ := FullPf.full_normal A skew
  rw [strengths unit eq ga nd,← standard_entry] at eq
  let U := Vᴴ.submatrix labels.symm labels.symm
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix,conjTranspose_conjTranspose,submatrix_mul_equiv,
      Matrix.mul_eq_one_comm.mp unit,submatrix_one_equiv]
  refine ⟨U,?_,?_⟩
  · intro i j
    rw [← Matrix.one_apply (α:=ℂ),← hu]
    rfl
  have back : W = A.submatrix labels.symm labels.symm := by
    simp [A,submatrix_submatrix]
  have result : U * W * Uᵀ = Matrix.of std := by
    rw [back]
    unfold U
    rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,eq]
    simp [submatrix_submatrix]
  exact Matrix.of.injective ((turn_matrix U W).trans result)

theorem canonical (x : Input) (w : Form) (hw : Alt w)
    (norm : ∀ i j, ∑ k, w i k * conj (w j k) = if i=j then (9:ℂ)/25 else 0)
    (e : ∃ z : ℂ, load x = z • make w (make w vac)) :
    ∃ (U : Orbit16.Matrix10) (z : ℂ), Unitary16.Unitary U ∧
      load (Cut16.move U x) = z • make std (make std vac) := by
  obtain ⟨U,hu,r⟩ := rotate w hw norm
  obtain ⟨z,hz⟩ := e
  refine ⟨U,z,hu,tensor_inj (load_grade _) (square_grade _ _) ?_⟩
  rw [Cut16.transform,hz,covariant U w hw z (by rw [r];exact standard_alt),r]

#print axioms rotate
#print axioms canonical
end YangOrbit
