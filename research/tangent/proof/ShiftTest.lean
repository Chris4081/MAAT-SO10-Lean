import ComplexBlocks
import ChartCoverage

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ

def special : Row := (-1296,0,-580,0,720)
def disc (y : ℝ) := 720*y^4-580*y^2-1296
def value (r : Row) (y : ℝ) : ℝ :=
  let (a,b,c,d,e) := r
  a + b*y + c*y^2 + d*y^3 + e*y^4

def translated (r : Row) : Row :=
  let (a,b,c,d,e) := r
  (400^4*a+400^3*537*b+400^2*537^2*c+400*537^3*d+537^4*e,
   400^3*b+2*400^2*537*c+3*400*537^2*d+4*537^3*e,
   400^2*c+3*400*537*d+6*537^2*e,
   400*d+4*537*e, e)

def valid (r : Row) : Bool :=
  if r = special then true else
  let (a,b,c,d,e) := translated r
  decide (0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e)

theorem translate (r : Row) (y : ℝ) :
    value (translated r) (400*y-537) = 400^4 * value r y := by
  obtain ⟨a,b,c,d,e⟩ := r
  simp only [value,translated]
  push_cast
  ring

theorem beyond (y : ℝ) (hy : 0 ≤ y) (d : 0 ≤ disc y) : 537/400 < y := by
  by_contra! h
  have t := pow_le_pow_left₀ hy h 2
  unfold disc at d
  linarith only [d,mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ (720:ℝ)*(y^2+(537/400)^2)-580 by
    linarith only [sq_nonneg y])]

theorem valid_positive (r : Row) (h : valid r = true)
    (y : ℝ) (hy : 0 ≤ y) (d : 0 ≤ disc y) : 0 ≤ value r y := by
  by_cases e : r = special
  · rw [e]; norm_num [special,value];unfold disc at d;linarith only [d]
  have z : 0 ≤ 400*y-537 := by linarith only [beyond y hy d]
  suffices 0 ≤ value (translated r) (400*y-537) by
    rw [translate] at this
    linarith only [this]
  rw [valid,if_neg e] at h
  obtain ⟨a,b,c,k,l,w⟩ : ∃ a b c k l, translated r = (a,b,c,k,l) := by
    obtain ⟨a,b,c,k,l⟩ := translated r
    exact ⟨a,b,c,k,l,rfl⟩
  rw [w] at h ⊢
  simp only [decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hk,hl⟩ := h
  simp only [value]; positivity

theorem sharp_gate (y : ℝ) :
    0 ≤ disc y ↔ (29/72 + Real.sqrt 254305 / 360 ≤ y^2) := by
  have t : Real.sqrt 254305 ^ 2 = 254305 := Real.sq_sqrt (by norm_num)
  have l : 145 < Real.sqrt 254305 := by nlinarith only [t,Real.sqrt_nonneg 254305]
  have p : 0 < y^2 - 29/72 + Real.sqrt 254305 / 360 := by linarith only [l,sq_nonneg y]
  have k : disc y = 720*(y^2 - 29/72 + Real.sqrt 254305 / 360) *
      (y^2-(29/72 + Real.sqrt 254305 / 360)) := by unfold disc;linarith only [t]
  rw [k,mul_nonneg_iff_of_pos_left (by positivity),sub_nonneg]

theorem critical_plane (y : ℝ) :
    (∀ u v : ℝ, 0 ≤ (18*y^2+18)*u^2+2*y*u*v+(10*y^2-18)*v^2) ↔ 0 ≤ disc y := by
  rw [BasisF.discriminant]
  unfold disc
  constructor
  · rintro ⟨_,_,h⟩;linarith only [h]
  intro d
  have k := beyond |y| (abs_nonneg _) (by
    unfold disc; rw [show |y|^4=(|y|^2)^2 by ring,sq_abs];linarith only [d])
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 537/400) k.le 2
  rw [sq_abs] at t
  exact ⟨by positivity,by linarith only [t],by linarith only [d]⟩

end LinearF
#check LinearF.translate
#print axioms LinearF.translate
#check LinearF.beyond
#print axioms LinearF.beyond
#check LinearF.valid_positive
#print axioms LinearF.valid_positive
#check LinearF.sharp_gate
#print axioms LinearF.sharp_gate
#check LinearF.critical_plane
#print axioms LinearF.critical_plane
