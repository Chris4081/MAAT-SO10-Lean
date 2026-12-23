import ProjectionCompatibility.Minors
import ProjectionCompatibility.Form
import ProjectionCompatibility.Budget
namespace FullPf
open Matrix Finset PCT.Profil PCT.FixedD
noncomputable section
variable {K E M : Type*} [RCLike K] [Fintype M] [Fintype E] {r : ℕ}

def model (d : E → ℝ) (V : Matrix M (E × Bool) K) : Matrix M M K :=
  skew (fun i => (d i : K)) V

omit [Fintype M] in
theorem model_skew (d : E → ℝ) (V : Matrix M (E × Bool) K) :
    (model d V)ᵀ = -model d V := by
  simp [model,skew,transpose_sub]

variable [LinearOrder E]

theorem model_value (d : E → ℝ) (V : Matrix M (E × Bool) K) (F : Matrix (Rows r) M K) :
    g (model d V) F = ∑ S ∈ univ.powersetCard r, (∏ i ∈ S, d i) • minor (F * V) S := by
  rw [g,model,gram_minors]
  simp [RCLike.real_smul_eq_coe_mul]

theorem mixture (d : E → ℝ) (V : Matrix M (E × Bool) K) (F : Matrix (Rows r) M K)
    (A : Finset E) (hc : A.card = r) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i ∈ A, t ≤ d i) :
    g (model d V) F = (∏ i ∈ A, d i) •
      (∑ e : E → Bool, wt (fun i => d i/t) A e •
        ((∏ i ∈ A, sign (e i)) • g (model (fun i => sign (e i)) V) F)) := by
  simp_rw [model_value]
  exact (signed_sum d A ht ha (univ.powersetCard r)
    (fun S h => (mem_powersetCard.mp h).2.trans hc.symm) (minor (F * V))).symm

theorem mixture_derivative (d : E → ℝ) (V : Matrix M (E × Bool) K)
    (F H : Matrix (Rows r) M K)
    (A : Finset E) (hc : A.card = r) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i ∈ A, t ≤ d i) :
    rowDer (model d V) F H = (∏ i ∈ A, d i) •
      (∑ e : E → Bool, wt (fun i => d i/t) A e •
        ((∏ i ∈ A, sign (e i)) • rowDer (model (fun i => sign (e i)) V) F H)) := by
  simp_rw [row_formula, fun i => mixture d V (F.updateRow i (H i)) A hc ht ha,smul_sum]
  rw [sum_comm]
end
end FullPf
