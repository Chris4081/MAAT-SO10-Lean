import FullTangent
import TiltDecision

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

open Module

def constraints (x : Input) : FrameBudget.Field →ₗ[ℝ] ℝ × ℝ :=
  ((fderiv ℝ N x).toLinearMap.comp emb.symm.toLinearMap).prod
    ((fderiv ℝ level x).toLinearMap.comp emb.symm.toLinearMap)

theorem surj (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : Function.Surjective (constraints x) := by
  obtain ⟨v,hv⟩ := nonsingular x n p q
  rw [normalResponse,directional_critical level smooth_level] at hv
  have a : fderiv ℝ N x x = 2 := by
    rw [radial_derivative,Audit.radial,real_line,one_smul,← norm_emb,map_add,norm_add_sq_real,
      real_inner_self_eq_norm_sq,norm_emb,n];norm_num
  have b := PairProbe.euler level smooth_level radius_level_smul x
  rw [level,S_purity,n,p] at b
  norm_num at b
  rintro ⟨r,s⟩
  let c := s / fderiv ℝ level x v
  refine ⟨emb (((r-c*fderiv ℝ N x v)/2) • x + c • v),?_⟩
  change (fderiv ℝ N x (emb.symm (emb _)), fderiv ℝ level x (emb.symm (emb _))) = (r,s)
  rw [LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · change fderiv ℝ N x (((r-c*fderiv ℝ N x v)/2) • x + c • v) = r
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,a];ring
  · change fderiv ℝ level x (((r-c*fderiv ℝ N x v)/2) • x + c • v) = s
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,b,mul_zero,zero_add]
    exact div_mul_cancel₀ _ hv

theorem tangent_dim (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : finrank ℝ (tangent x) = 418 := by
  have h := (constraints x).finrank_range_add_finrank_ker
  have a : finrank ℝ FrameBudget.Field = 420 := by
    rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace]
    simp
  have b : LinearMap.ker (constraints x) = tangent x := LinearMap.ker_prod _ _
  rw [a,b,LinearMap.range_eq_top.mpr (surj x n p q),finrank_top,finrank_prod,finrank_self] at h
  omega

theorem slice_split (x : Input) (P : Submodule ℝ FrameBudget.Field) (le : P ≤ tangent x) :
    finrank ℝ (FullTest.slice x P) + finrank ℝ P = finrank ℝ (tangent x) := by
  let S := FullTest.slice x P
  have e : P ⊔ S = tangent x := by
    refine le_antisymm (sup_le le inf_le_left) ?_
    intro z hz
    have a : P.starProjection z ∈ P := by
      rw [Submodule.starProjection_apply]; exact Subtype.property _
    exact Submodule.mem_sup.mpr ⟨_,a,z-P.starProjection z,
      ⟨(tangent x).sub_mem hz (le a),Submodule.sub_starProjection_mem_orthogonal z⟩,
      by abel⟩
  have d : Disjoint P S := (Submodule.orthogonal_disjoint P).mono_right inf_le_right
  have r := Submodule.finrank_sup_add_finrank_inf_eq P S
  rw [e,d.eq_bot,finrank_bot,add_zero,add_comm] at r
  exact r.symm

def basisCol (P : Submodule ℝ FrameBudget.Field) (i : Fin (finrank ℝ P)) : Input :=
  emb.symm ((stdOrthonormalBasis ℝ P i).val)

theorem basis_span (P : Submodule ℝ FrameBudget.Field) (w : Input) :
    emb w ∈ P ↔ ∃ c : Fin (finrank ℝ P) → ℝ, (∑ i, c i • basisCol P i) = w := by
  let b := stdOrthonormalBasis ℝ P
  constructor
  · intro h
    let z : P := ⟨emb w,h⟩
    refine ⟨fun i => b.repr z i,?_⟩
    apply emb.injective
    have s := congrArg P.subtype (b.sum_repr z)
    simp only [map_sum,map_smul,basisCol,LinearEquiv.apply_symm_apply]
    simpa only [map_sum,map_smul,Submodule.subtype_apply,b,z] using s
  rintro ⟨c,rfl⟩
  rw [map_sum]
  exact Submodule.sum_mem _ (fun i _ => by
    rw [map_smul,basisCol,LinearEquiv.apply_symm_apply]
    exact Submodule.smul_mem _ _ (Subtype.property _))

theorem basis_test (x : Input) (k : ℝ) (P : Submodule ℝ FrameBudget.Field) :
    FullTest.passes x k P ↔ (FullTest.mat x k (basisCol P)).PosSemidef :=
  FullTest.one_matrix x k P _ (basis_span P)

end FT
#check FT.surj
#print axioms FT.surj
#check FT.tangent_dim
#print axioms FT.tangent_dim
#check FT.slice_split
#print axioms FT.slice_split
#check FT.basis_span
#print axioms FT.basis_span
#check FT.basis_test
#print axioms FT.basis_test
