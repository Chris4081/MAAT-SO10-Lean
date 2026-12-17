import MAATSO10.Probes
noncomputable section
namespace MAAT

theorem interpolation {F : Four → ℝ} (hf : QuartF F) (v w : ℝ) (Y : Four) :
    row v (fun x => F x + w*C x) Y =
    v^2*(F (unitBlade+Y)+F (unitBlade-Y)-2*F unitBlade-2*F Y) +
    v*w*(C (unitBlade+Y)+C (unitBlade-Y)-2*C unitBlade) := by
  obtain ⟨a,b,c,h⟩ := hf unitBlade Y
  let m := 3/8 * (op unitBlade * op unitBlade * op Y).trace
  let n := 3/8 * (op Y * op Y * op unitBlade).trace
  have hc : ∀ s t : ℝ, C (s • unitBlade+t • Y) =
      s^3*C unitBlade+t*(s^2*m)+t^2*(s*n)+t^3*C Y := by
    intro s t
    rw [cubicTaylor,C_scale]
    simp only [op_scale,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,m,n]
    ring
  have he : (fun t => F (line (X₀ v) Y t)+w*C (line (X₀ v) Y t)) =
      fun t => (v^4*F unitBlade+w*v^3*C unitBlade) +
        t*(v^3*a+w*v^2*m)+t^2*(v^2*b+w*v*n)+t^3*(v*c+w*C Y)+t^4*F Y := by
    funext t
    rw [line,X₀,h,hc]; ring
  unfold row
  rw [he,derivative_of_four]
  have h₁ := h 1 1
  have h₂ := h 1 (-1)
  have h₃ := hc 1 1
  have h₄ := hc 1 (-1)
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]; ring
end MAAT
