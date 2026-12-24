import Hessian.Variation
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix

/- Characterize the sum of the largest eigenvalues by an actual maximum
   and identify its value with the trace on the selected subspace. -/
noncomputable section
namespace MovingTrace
open Matrix Finset Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def total (t : ι → ℝ) (k : ℕ) :=
  sSup {a : ℝ | ∃ s : Finset ι, s.card = k ∧ ∑ i ∈ s, t i = a}

theorem cutoff (t : ι → ℝ) (s : Finset ι) (c : ℝ) (hs : ∀ i, i ∈ s ↔ c < t i) :
    total t s.card = ∑ i ∈ s, t i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨s,rfl,rfl⟩,?_⟩
  rintro a ⟨v,hv,rfl⟩
  have b : ∑ i ∈ v, (t i-c) ≤ ∑ i ∈ s, (t i-c) := by
    rw [← filter_mem_eq_inter (s:=univ) (t:=v) |>.trans (univ_inter v),
        ← filter_mem_eq_inter (s:=univ) (t:=s) |>.trans (univ_inter s),
        sum_filter,sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h : i ∈ v <;> by_cases k : i ∈ s <;>
      simp [h,k] <;> first | exact le_of_not_gt (mt (hs i).mpr k) | exact ((hs i).mp k).le
  simpa only [sum_sub_distrib,sum_const,hv,sub_le_sub_iff_right] using b

theorem transport (B S M : Mat ι) (u : Finset ι) (c : ℝ) (s : IsUnit S.det)
    (link : M*S=S*B)
    (sep : ∀ (v : ι → ℂ) (l : ℝ), B *ᵥ v = (l:ℂ) • v →
      proj u *ᵥ v = if c < l then v else 0)
    (v : ι → ℂ) (l : ℝ) (h : M *ᵥ v = (l:ℂ) • v) :
    (S * proj u * S⁻¹) *ᵥ v = if c < l then v else 0 := by
  have eq : B * S⁻¹ = S⁻¹ * M := by
    calc
      _ = S⁻¹ * (S*B) * S⁻¹ := by rw [←Matrix.mul_assoc S⁻¹,nonsing_inv_mul _ s,one_mul]
      _ = _ := by rw [←link,← mul_assoc S⁻¹ M S,mul_assoc _ S S⁻¹, mul_nonsing_inv _ s,mul_one]
  have z : B *ᵥ (S⁻¹ *ᵥ v) = (l:ℂ) • (S⁻¹ *ᵥ v) := by
    rw [mulVec_mulVec,eq,←mulVec_mulVec,h,mulVec_smul]
  rw [←mulVec_mulVec,←mulVec_mulVec,sep _ _ z]
  split <;> simp only [mulVec_mulVec,mul_nonsing_inv _ s,one_mulVec,mulVec_zero]

theorem selected (M P : Mat ι) (h : M.IsHermitian) (k : ℕ) (tr : P.trace = (k:ℂ))
    (c : ℝ) (sel : ∀ (v : ι → ℂ) (l : ℝ), M *ᵥ v = (l:ℂ) • v →
      P *ᵥ v = if c < l then v else 0) :
    (P*M).trace.re = total h.eigenvalues k := by
  let U : Mat ι := h.eigenvectorUnitary
  let t := h.eigenvalues
  let s : Finset ι := univ.filter (fun i => c < t i)
  have st (i : ι) : i ∈ s ↔ c < t i := by simp [s]
  have e (i : ι) : M *ᵥ U.col i = (t i : ℂ) • U.col i := by
    have a := h.mulVec_eigenvectorBasis i
    change M *ᵥ (h.eigenvectorBasis i).ofLp =
      (t i : ℂ) • (h.eigenvectorBasis i).ofLp
    simpa only [Complex.coe_smul] using a
  have ep : P*U = U*proj s := by
    ext i j : 1
    rw [proj,mul_diagonal]
    change (P *ᵥ U.col j) i = _
    rw [sel _ _ (e j)]
    by_cases a : c < t j <;> simp [st,a,Matrix.col]
  have em : M*U = U*ref t := by
    ext i j : 1
    rw [ref,mul_diagonal]
    change (M *ᵥ U.col j) i = _
    rw [e]
    simp [Matrix.col,mul_comm]
  have vv : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  have r (A B : Mat ι) (g : A*U=U*B) : A.trace=B.trace := by
    calc
      _ = (A*U*Uᴴ).trace := by rw [mul_assoc,vv,mul_one]
      _ = _ := by rw [g,trace_mul_cycle,show Uᴴ * U = 1 from
                        Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2,one_mul]
  have card : s.card=k := by
    have eq := (r _ _ ep).symm.trans tr
    simp [proj,trace_diagonal] at eq
    exact eq
  have g : (P*M)*U=U*(proj s * ref t) := by rw [mul_assoc,em,←mul_assoc,ep,mul_assoc]
  rw [r _ _ g,←card,cutoff t s c st,proj,ref,diagonal_mul_diagonal,trace_diagonal]
  simp [Complex.re_sum,ite_mul]
end MovingTrace
