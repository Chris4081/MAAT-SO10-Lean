import OrbitConclusion

/- General compression lemmas used by TOrbit and TTest.
   The arbitrary submodule P can cover diagonal phase velocities as well. -/
noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
namespace FullTest

def slice (x : Input) (P : Submodule ℝ Field) := tangent x ⊓ Pᗮ

def passes (x : Input) (k : ℝ) (T : Submodule ℝ Field) : Prop :=
  ∀ w : Input, emb w ∈ T → 0 ≤ Kform x k w w

theorem compress (x : Input) (k : ℝ) (P : Submodule ℝ Field)
    (ht : P ≤ tangent x)
    (hn : ∀ u : Input, emb u ∈ P → ∀ w : Input,
      Kform x k (w-u) (w-u) = Kform x k w w) :
    passes x k (tangent x) ↔ passes x k (slice x P) := by
  constructor
  · intro h w hw
    exact h w hw.1
  intro h w hw
  let u := emb.symm (P.orthogonalProjection (emb w)).val
  have he : emb u = P.starProjection (emb w) := emb.apply_symm_apply _
  have hu : emb u ∈ P := by
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.property _
  have hm : emb (w-u) ∈ slice x P := by
    rw [map_sub]
    refine ⟨(tangent x).sub_mem hw (ht hu), ?_⟩
    rw [he]
    exact Submodule.sub_starProjection_mem_orthogonal (K:=P) (emb w)
  rw [← hn u hu w]
  exact h _ hm

def offDiag (x : Input) := LinearMap.range (emb.toLinearMap.comp (V x))

theorem compress90 (x : Input) (k : ℝ) (st : Slope x k) :
    passes x k (tangent x) ↔ passes x k (slice x (offDiag x)) := by
  apply compress
  · rintro _ ⟨c,rfl⟩
    exact vel_tan x c
  intro u hu w
  obtain ⟨c,hc⟩ := hu
  change emb (vel x c) = emb u at hc
  rw [← emb.injective hc,k_diag,k_diag]
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using
    congrArg (fun z : ℝ => -z) (Audit.null_orbit x k st c w (-1))

variable {ι : Type} [Fintype ι]
def mat (x : Input) (k : ℝ) (a : ι → Input) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Kform x k (a i) (a j)

theorem eval (x : Input) (k : ℝ) (a : ι → Input) (c : ι → ℝ) :
    c ⬝ᵥ (mat x k a) *ᵥ c =
      Kform x k (∑ i, c i • a i) (∑ i, c i • a i) := by
  simp only [Matrix.mulVec,dotProduct,mat,Matrix.of_apply,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem one_matrix (x : Input) (k : ℝ) (T : Submodule ℝ Field) (a : ι → Input)
    (span : ∀ w : Input, emb w ∈ T ↔ ∃ c : ι → ℝ, (∑ i, c i • a i) = w) :
    passes x k T ↔ (mat x k a).PosSemidef := by
  constructor
  · intro h
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      exact k_symm x k (a j) (a i)
    intro c
    rw [star_trivial,eval]
    exact h _ ((span _).mpr ⟨c,rfl⟩)
  intro h w hw
  obtain ⟨c,rfl⟩ := (span w).mp hw
  have hc := h.2 c
  rwa [star_trivial,eval] at hc

theorem local_scalar (d κ e : ℝ) (hd : 0 ≤ d) (hr : d ≤ 1/200)
    (hk : 16*d^2 - 25924*d^4 ≤ κ)
    (he : e ≤ -κ + 1376*d^3 + 803*d^4) :
    3*e ≤ -24*d^2 := by
  have h3 := mul_le_mul_of_nonneg_right hr (sq_nonneg d)
  have h4 := mul_le_mul_of_nonneg_right hr (pow_nonneg hd 3)
  nlinarith [sq_nonneg d]

#check eval
#print axioms eval
#check compress
#print axioms compress
#check compress90
#print axioms compress90
#check one_matrix
#print axioms one_matrix
#check local_scalar
#print axioms local_scalar
end FullTest
end FrameBudget
