import ExampleB

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def tL : ℝ := -0.664306773620792
def tR : ℝ := -0.664306773620790
def quartB (t : ℝ) := 26*t^4-59*t^3+198*t^2+111*t-36
def kB (t : ℝ) := 27*(130*t^5-199*t^4+694*t^3+391*t^2-348*t-108)/(80*(t^2-3)^2)
def cB (t : ℝ) := Real.sqrt (11/(15*(3-t^2)))
def bB (t : ℝ) := Real.sqrt ((6-13*t^2)/(45*(3-t^2)))
def modelB (t : ℝ) := fieldB (t*cB t) (bB t) (cB t)

theorem rootB : ∃ t ∈ Set.Icc tL tR, quartB t = 0 := by
  obtain ⟨t,h,v⟩ := intermediate_value_Icc (show tL ≤ tR by norm_num [tL,tR])
    (f:=fun r => -quartB r) (by unfold quartB;fun_prop)
    (show (0:ℝ) ∈ Set.Icc (-quartB tL) (-quartB tR) by norm_num [Set.mem_Icc,tL,tR,quartB])
  exact ⟨t,h,neg_eq_zero.mp v⟩

theorem kB_le (t : ℝ) (h : t ∈ Set.Icc tL tR) : kB t ≤ 2 := by
  let s := t+2/3
  have p : 0 ≤ s := by unfold s; linarith only [h.1,show tL = -0.664306773620792 by rfl]
  have u : s ≤ 1/300 := by unfold s; linarith only [h.2,show tR = -0.664306773620790 by rfl]
  have lo : -1 < t := by unfold s at p; linarith only [p]
  have hi : t < 0 := by unfold s at u; linarith only [u]
  have a : t^2-3 < 0 := by nlinarith only [lo,hi]
  unfold kB
  rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_ne_zero a.ne))]
  have e3 := pow_le_pow_left₀ p u 3
  have e5 := pow_le_pow_left₀ p u 5
  have eq : t = s-2/3 := by unfold s;ring
  rw [eq]
  linarith only [u,e3,e5,sq_nonneg s,sq_nonneg (s^2)]

theorem detectB (t : ℝ) (h : t ∈ Set.Icc tL tR) :
    N (modelB t) = 1 ∧ P₁ (modelB t) = 7/54 ∧ oneMass (modelB t) = 0 ∧
    LeastFrame (modelB t) ∧ ¬ (combined (modelB t) (kB t) standard).PosSemidef := by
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
  obtain ⟨n,p,o,m,_,_,fail⟩ := real_B _ _ _ _ f g q z (kB_le t h)
  exact ⟨n,p,o,m,fail⟩

theorem exampleB : ∃ t ∈ Set.Icc tL tR, quartB t = 0 ∧ N (modelB t) = 1 ∧
    P₁ (modelB t) = 7/54 ∧ oneMass (modelB t) = 0 ∧ LeastFrame (modelB t) ∧
    ¬ (combined (modelB t) (kB t) standard).PosSemidef := by
  obtain ⟨t,h,e⟩ := rootB
  exact ⟨t,h,e,detectB t h⟩

end PairProbe
#check PairProbe.rootB
#print axioms PairProbe.rootB
#check PairProbe.kB_le
#print axioms PairProbe.kB_le
#check PairProbe.detectB
#print axioms PairProbe.detectB
#check PairProbe.exampleB
#print axioms PairProbe.exampleB
