import PolynomialTable
import JointConclusion

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

open Filter Topology
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def mirror (r : Row) : Row :=
  let (a,b,c,d,e) := r
  (a,-b,c,-d,e)
theorem reflected : table.all (fun r => valid (mirror r)) = true := by decide +kernel

theorem finite_test (y : ℝ) :
    (∀ r ∈ table, 0 ≤ value r y) ↔ (29/72 + Real.sqrt 254305 / 360 ≤ y^2) := by
  rcases le_total 0 y with p|p
  · exact table_iff y p
  constructor
  · intro h
    apply (sharp_gate y).mp
    have e := h _ exceptional
    norm_num [value,special] at e
    unfold disc;linarith only [e]
  intro d r hr
  have t := valid_positive _ (List.all_eq_true.mp reflected r hr) (-y) (neg_nonneg.mpr p)
    ((sharp_gate _).mpr (by rwa [neg_sq]))
  obtain ⟨a,b,c,u,e⟩ := r
  have eq : value (mirror (a,b,c,u,e)) (-y) = value (a,b,c,u,e) y := by
    simp only [value,mirror]; push_cast; ring
  exact eq ▸ t

theorem low_root :
    ∃! y : ℝ, y ∈ Set.Ioo 2 3 ∧ 26*y^4-577*y^2+1973=0 := by
  let f (t : ℝ) := 26*t^4-577*t^2+1973
  have c : Continuous f := by unfold f;fun_prop
  obtain ⟨y,h,e⟩ := intermediate_value_Icc' (show (2:ℝ) ≤ 3 by norm_num) c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 3) (f 2) by constructor <;> norm_num [f])
  have l : 2 < y := h.1.lt_of_ne (by intro a;rw [←a] at e; norm_num [f] at e)
  have r : y < 3 := h.2.lt_of_ne (by intro a;rw [a] at e; norm_num [f] at e)
  refine ⟨y,⟨⟨l,r⟩,e⟩,?_⟩
  rintro t ⟨⟨a,k⟩,b⟩
  have neg : 26*(t^2+y^2)-577 < 0 := by
    nlinarith only [mul_pos (sub_pos.mpr k) (show 0 < 3+t by linarith),
      mul_pos (sub_pos.mpr r) (show 0 < 3+y by linarith)]
  have z : (t-y)*(t+y)*(26*(t^2+y^2)-577) = 0 := by
    unfold f at e; linarith only [e,b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right neg.ne)).resolve_right
    (by linarith only [l,a]))

theorem root_certificate (y : ℝ) (p : 2 ≤ y) (e : 26*y^4-577*y^2+1973=0) :
    (2270+90*y^2+4*y^4)/(32+y^2)^2=56/27 ∧ (∀ r ∈ table, 0 ≤ value r y) ∧
    58+27*(60+36*y^2)/(32+y^2)^2 < 89 := by
  refine ⟨moment y e,(finite_test y).mpr ?_,?_⟩
  · have t : Real.sqrt 254305 ^ 2 = 254305 := Real.sq_sqrt (by norm_num)
    nlinarith only [show Real.sqrt 254305 < 600 by nlinarith only [t],
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) p 2]
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith only [sq_nonneg (y^2),sq_nonneg y]

/-- Divide the four-sector identity by the positive squared cosine product.
    No fixed fourth-order coefficient can repair an indefinite quadratic part. -/
theorem critical_descent (y K : ℝ) (d : disc y < 0) :
    ∃ s t : ℝ, (18*y^2+18)*s^2+2*y*s*t+(10*y^2-18)*t^2+K*s^2*t^2 < 0 := by
  have z := mt (critical_plane y).mp d.not_ge
  push Not at z
  obtain ⟨u,v,b⟩ := z
  let a := (18*y^2+18)*u^2+2*y*u*v+(10*y^2-18)*v^2
  have h : Continuous (fun r : ℝ => a + r^2*(K*u^2*v^2)) := by fun_prop
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, a+r^2*(K*u^2*v^2) < 0 :=
    (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (show a+(0:ℝ)^2*(K*u^2*v^2) < 0 by simpa [a] using b))
  obtain ⟨r,l,p⟩ := (small.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioi 0)).exists
  refine ⟨r*u,r*v,?_⟩
  have m := mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < r from p)) l
  unfold a at m
  linarith only [m]

end LinearF
#check LinearF.reflected
#print axioms LinearF.reflected
#check LinearF.finite_test
#print axioms LinearF.finite_test
#check LinearF.low_root
#print axioms LinearF.low_root
#check LinearF.root_certificate
#print axioms LinearF.root_certificate
#check LinearF.critical_descent
#print axioms LinearF.critical_descent
