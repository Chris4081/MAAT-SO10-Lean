import ParameterGate
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


open Filter Topology
/-- Numerator of the ordered singleton sum after the two turns.
    s,t are half-angle chart parameters (tangents of the rotation angles).
    c is the real part of the product of the off-diagonal phases. -/
def movedSum (y s t c : ℝ) : ℝ :=
  let p0123 : ℝ := s^2
  let p0135 : ℝ := 9*(1+t^2)
  let p0139 : ℝ := s^2*t^2
  let p0146 : ℝ := 1+t^2
  let p0237 : ℝ := 1
  let p0256 : ℝ := 4*(1+s^2)
  let p0357 : ℝ := 9*s^2*(1+t^2)
  let p0368 : ℝ := 4*(1+s^2)*(1+t^2)
  let p0379 : ℝ := t^2
  let p0458 : ℝ := 9*(1+s^2)*(1+t^2)
  let p0467 : ℝ := s^2*(1+t^2)
  let p0569 : ℝ := 4*t^2*(1+s^2)
  let p1236 : ℝ := s^2*t^2+y^2-2*s*t*y*c
  let p1245 : ℝ := t^2
  let p1278 : ℝ := 1+s^2
  let p1369 : ℝ := s^2+t^2*y^2+2*s*t*y*c
  let p1459 : ℝ := 1
  let p1789 : ℝ := t^2*(1+s^2)
  let p2367 : ℝ := s^2*y^2+t^2+2*s*t*y*c
  let p2457 : ℝ := s^2*t^2
  let p3456 : ℝ := (1+s^2)*(1+t^2)
  let p3679 : ℝ := s^2*t^2*y^2+1-2*s*t*y*c
  let p4579 : ℝ := s^2
  2*(p0123*(p0458+p0467+p0569+p1459+p1789+p2457+p3456+p3679) +
     p0135*(p0467+p1278+p1789+p2367+p2457+p3679+p4579) +
     p0139*(p0256+p0458+p0467+p1245+p1278+p2367+p3456+p4579) +
     p0146*(p0237+p0357+p0379+p1278+p1789+p2367+p2457+p3679+p4579) +
     p0237*(p0458+p0569+p1245+p1369+p1789+p3456+p4579) +
     p0256*(p0379+p1278+p1369+p1459+p3679+p4579) +
     p0357*(p1236+p1245+p1278+p1369+p1459+p1789) +
     p0368*(p1278+p1789) +
     p0379*(p0458+p1236+p1278+p1459+p2457+p3456) +
     p0458*(p1278+p1789) +
     p0467*(p1236+p1245+p1278+p1369+p1459+p1789) +
     p0569*(p1236+p1245+p1789+p2367+p2457) +
     p1236*(p1459+p1789+p2457) +
     p1245*(p1369+p1789+p2367) +
     p1278*(p1369+p1459+p3679+p4579) +
     p1369*(p4579) +
     p1459*(p3679) +
     p1789*(p2367+p2457) +
     p2367*(p4579) +
     p2457*(p3679))

def cost (y s t c : ℝ) : ℝ :=
  2*(movedSum y s t c-(118+2*y^2)*(1+s^2)^2*(1+t^2)^2)

def block (y c u v : ℝ) :=
  (18*y^2+18)*u^2 - 2*y*c*u*v + (10*y^2-18)*v^2

set_option maxHeartbeats 15000000
theorem expand_cost (y s t c : ℝ) :
    cost y s t c = block y c (2*s*(1-t^2)) (2*t*(1-s^2)) +
      16*(29*y^2-1)*s^2*t^2 := by
  unfold cost movedSum block
  dsimp only
  ring

theorem all_phases (y : ℝ) (d : 0 ≤ disc y) (c : ℝ) (h : |c| ≤ 1) (u v : ℝ) :
    0 ≤ block y c u v := by
  have r := (critical_plane y).mpr d u v
  have l := (critical_plane y).mpr d u (-v)
  have a : 0 ≤ 1-c := by linarith only [(abs_le.mp h).2]
  have b : 0 ≤ 1+c := by linarith only [(abs_le.mp h).1]
  unfold block
  linarith only [mul_nonneg a r,mul_nonneg b l]

theorem finite_turn (y c : ℝ) (d : ¬ 0 ≤ disc y) (h : c=1 ∨ c= -1) :
    ∃ s t : ℝ, cost y s t c < 0 := by
  have z := mt (critical_plane y).mp d
  push Not at z
  obtain ⟨u,v,b⟩ := z
  let a := fun r : ℝ => block y c (2*u*(1-(r*c*v)^2)) (-2*c*v*(1-(r*u)^2)) +
      16*(29*y^2-1)*r^2*u^2*(c*v)^2
  have cont : Continuous a := by unfold a block;fun_prop
  have l : a 0 < 0 := by
    unfold a block
    rcases h with rfl|rfl <;> linarith only [b]
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, a r < 0 :=
    (cont.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually (gt_mem_nhds l)
  obtain ⟨r,p,g⟩ := (small.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioi 0)).exists
  refine ⟨r*u,-r*c*v,?_⟩
  have e : cost y (r*u) (-r*c*v) c = r^2*a r := by
    rw [expand_cost]
    unfold a block; ring
  rw [e]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < r from g)) p

theorem exact_threshold (y : ℝ) :
    (∀ s t c : ℝ, |c| ≤ 1 → 0 ≤ cost y s t c) ↔
      Real.sqrt (29/72 + Real.sqrt 254305 / 360) ≤ |y| := by
  rw [Real.sqrt_le_iff,sq_abs,and_iff_right (abs_nonneg y),←sharp_gate]
  constructor
  · intro l
    by_contra d
    obtain ⟨u,v,b⟩ := finite_turn y 1 d (Or.inl rfl)
    exact b.not_ge (l u v 1 (by norm_num))
  intro d s t c h
  have e := (sharp_gate y).mp d
  have r : 0 ≤ 29*y^2-1 := by linarith only [e,Real.sqrt_nonneg 254305]
  rw [expand_cost]
  exact add_nonneg (all_phases _ d c h _ _) (by positivity)

end Audit
#check Audit.expand_cost
#print axioms Audit.expand_cost
#check Audit.all_phases
#print axioms Audit.all_phases
#check Audit.finite_turn
#print axioms Audit.finite_turn
#check Audit.exact_threshold
#print axioms Audit.exact_threshold
