import TiltSaddles

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem tilt_on_B (t : ℝ) (h : t ∈ Set.Icc tL tR) :
    let x := modelB t
    let u := tiltDir (ampB (t*cB t) (bB t) (cB t)) 4 6
    N x = 1 ∧ P₁ x = 7/54 ∧ emb u ∈ tangent x ∧ Kform x (kB t) u u < 0 := by
  have lo : -0.665 ≤ t := (show -0.665 ≤ tL by norm_num [tL]).trans h.1
  have hi : t ≤ -0.664 := h.2.trans (by norm_num [tR])
  have u : t^2 ≤ 0.443 := by nlinarith only [lo,hi]
  have l : 0.44 ≤ t^2 := by nlinarith only [hi]
  have pos : 0 < 3-t^2 := by linarith
  have eb : bB t^2 = (6-13*t^2)/(45*(3-t^2)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have ec : cB t^2 = 11/(15*(3-t^2)) := Real.sq_sqrt (by positivity)
  have f : (t*cB t)^2 + 3*bB t^2 = 2/15 := by
    rw [mul_pow,eb,ec]
    field_simp
    ring
  have g : bB t^2 + cB t^2 = 13/45 := by
    rw [eb,ec]
    field_simp
    ring
  have q : bB t^2 ≤ 1/200 := by
    rw [eb,div_le_iff₀ (by positivity)]
    linarith
  have z : t*cB t*cB t ≤ 0 := by
    rw [mul_assoc,←sq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact ⟨(detectB t h).1,(detectB t h).2.1,tiltB_negative _ _ _ _ f g q z (kB_le t h)⟩

def cL : ℝ := -3.553099173120090
def cR : ℝ := -3.553099173120070
def cubeC (t : ℝ) := 2*t^3+7*t^2+3*t+12
def kC (t : ℝ) := 27*(-2*t^5-t^4+26*t^3+17*t^2-84*t-36)/(16*(t^2-3)^2)
def cC (t : ℝ) := Real.sqrt (1/(3*(t^2-3)))
def bC (t : ℝ) := Real.sqrt (1/9-(cC t)^2)
def modelC (t : ℝ) := fieldB (t*cC t) (bC t) (cC t)

theorem rootC : ∃ t ∈ Set.Icc cL cR, cubeC t = 0 := by
  exact intermediate_value_Icc (show cL ≤ cR by norm_num [cL,cR])
    (f:=cubeC) (by unfold cubeC;fun_prop)
    (show (0:ℝ) ∈ Set.Icc (cubeC cL) (cubeC cR) by norm_num [Set.mem_Icc,cL,cR,cubeC])

theorem tilt_on_C (t : ℝ) (h : t ∈ Set.Icc cL cR) :
    let x := modelC t
    let u := tiltDir (ampB (t*cC t) (bC t) (cC t)) 0 2
    N x = 1 ∧ P₁ x = 7/54 ∧ emb u ∈ tangent x ∧ Kform x (kC t) u u < 0 := by
  have l : -3.554 ≤ t := (show -3.554 ≤ cL by norm_num [cL]).trans h.1
  have r : t ≤ -3.55 := h.2.trans (by norm_num [cR])
  have u : t^2 ≤ 12.64 := by nlinarith only [l,r]
  have v : 12.6 ≤ t^2 := by nlinarith only [r]
  have pos : 0 < t^2-3 := by linarith
  have cc : (cC t)^2 = 1/(3*(t^2-3)) := Real.sq_sqrt (by positivity)
  have lo : 0.0345 ≤ (cC t)^2 := by rw [cc,le_div_iff₀ (by positivity)];linarith
  have hi : (cC t)^2 ≤ 0.035 := by rw [cc,div_le_iff₀ (by positivity)];linarith
  have bb : (bC t)^2 = 1/9-(cC t)^2 := Real.sq_sqrt (by linarith)
  have kp : kC t ≤ 6 := by
    let y := -3.55-t
    have a : 0 ≤ y := by unfold y;linarith
    have b : y ≤ 0.004 := by unfold y;linarith
    rw [kC,div_le_iff₀ (by positivity),show t = -3.55-y by unfold y;ring]
    linarith only [b,pow_le_pow_left₀ a b 2,pow_le_pow_left₀ a b 3,
      pow_le_pow_left₀ a b 4,pow_le_pow_left₀ a b 5]
  apply tiltC_negative _ _ _ _ _ _ _ _ _ kp
  · rw [mul_pow,bb,cc]
    field_simp
    ring
  · linarith
  · linarith
  · linarith
  rw [mul_assoc,←sq]
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (cC t)),lo]

end PairProbe
#check PairProbe.tilt_on_B
#print axioms PairProbe.tilt_on_B
#check PairProbe.rootC
#print axioms PairProbe.rootC
#check PairProbe.tilt_on_C
#print axioms PairProbe.tilt_on_C
