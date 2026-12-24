import FermionGeometry.CFNormal16
import FermionGeometry.Fock16
noncomputable section
namespace VTest16
open Fock16
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 4200000
abbrev U := V (Fin 4)
abbrev Out := V (Fin 6)
abbrev B := EuclideanSpace.basisFun (Fin 4) ℂ
abbrev Table := Fin 4 → Fin 6 → ℂ

def metric (V0 : Table) := ∑ i, ∑ j, ‖V0 i j‖^2
def proj (J : U →ₗ[ℂ] Out) (V0 : Table) := (∑ i, ∑ j, J (B i) j * V0 i j).re

theorem cap (J : U →ₗ[ℂ] Out) (hJ : CF16.mass B J = 1) (V0 : Table) :
    (proj J V0)^2 ≤ metric V0 := by
  let a (p : Fin 4 × Fin 6) := J (B p.1) p.2
  let b (p : Fin 4 × Fin 6) := V0 p.1 p.2
  have ha : ∑ p, ‖a p‖^2 = 1 := by
    simp only [CF16.mass,EuclideanSpace.norm_sq_eq] at hJ
    rw [Fintype.sum_prod_type]
    exact hJ
  have hb : ∑ p, ‖b p‖^2 = metric V0 := by rw [Fintype.sum_prod_type];rfl
  have eq : proj J V0 = (∑ p, a p * b p).re := by rw [Fintype.sum_prod_type];rfl
  rw [eq,← sq_abs]
  have est := norm_sum_le Finset.univ (fun p => a p * b p)
  simp only [norm_mul] at est
  refine (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans est) 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖a p‖) (fun p => ‖b p‖)
  rwa [ha,hb,one_mul] at h

def raw (V0 : Table) : U →ₗ[ℂ] Out :=
  B.toBasis.constr ℂ (fun i => WithLp.toLp 2 fun j => conj (V0 i j))

theorem raw_apply (V0 : Table) (i : Fin 4) (j : Fin 6) : raw V0 (B i) j = conj (V0 i j) := by
  change raw V0 (B.toBasis i) j = _
  rw [raw,Module.Basis.constr_basis]
  rfl

theorem raw_mass (V0 : Table) : CF16.mass B (raw V0) = metric V0 := by
  simp only [CF16.mass,EuclideanSpace.norm_sq_eq,raw_apply,RCLike.norm_conj,metric]

theorem raw_test (V0 : Table) : proj (raw V0) V0 = metric V0 := by
  simp only [proj,raw_apply,Complex.re_sum,metric]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem test (V0 : Table) :
    ∃ J : U →ₗ[ℂ] Out, CF16.mass B J = 1 ∧ proj J V0 = Real.sqrt (metric V0) ∧
        ∀ V1, (proj J V1)^2 ≤ metric V1 := by
  obtain ⟨J,hJ,h⟩ := CF16.normalization B (raw V0)
  rw [raw_mass] at h
  refine ⟨J,hJ,?_,cap J hJ⟩
  have hn : 0 ≤ metric V0 := by unfold metric;positivity
  rcases hn.eq_or_lt with hz | hp
  · have c := cap J hJ V0
    rw [← hz, Real.sqrt_zero]
    nlinarith only [c,hz,sq_nonneg (proj J V0)]
  have scale (t : ℝ) : proj ((t:ℂ) • J) V0 = t * proj J V0 := by
    simp only [proj,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc,
      ← Finset.mul_sum,Complex.re_ofReal_mul]
  have t := raw_test V0
  rw [h,scale] at t
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hp).ne'
  rwa [← pow_two,Real.sq_sqrt hn]

end VTest16
