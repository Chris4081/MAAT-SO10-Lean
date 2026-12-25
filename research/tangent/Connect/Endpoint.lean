import Connect.Conclusion
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6200000

def normalResponse (y u : Input) := deriv (fun t => level (line y u t)) 0
def response (y u : Input) := deriv (fun t => objective y (line y u t)) 0
def Multipliers (y : Input) (a b : ℝ) : Prop :=
  (a,b) ≠ (0,0) ∧ ∀ v : Input, a*normalResponse y v + b*response y v = 0

theorem shift_line (u : Input) (d t : ℝ) :
    line (line starState u d) u t = line starState u (d+t) := by
  funext i
  simp only [line,Complex.ofReal_add]
  ring

/-- Eliminate the cubic coefficient by taking a derivative at the other
    endpoint. No division by a Lagrange multiplier or by 3-2d². -/
theorem chord_response (u : Input) (n : N u = 1) {d : ℝ} (hd : 0 < d)
    (close : N (line starState u d) = 1) :
    d * response (line starState u d) u =
      (3-2*d^2)*energy (line starState u d) - d^2*Q u + d^4*energy u := by
  obtain ⟨c,h,_⟩ := energy_poly u
  have he : HasDerivAt (fun t => energy (line starState u t))
      (0+2*d*Q u+3*d^2*c+4*d^3*energy u) d :=
    poly_at (a:=0) (fun t => by simpa only [zero_add,mul_zero] using h t) d
  have hn : HasDerivAt (fun t => N (line starState u t)) d d := by
    rw [funext (chord_norm u n hd close)]
    have id := hasDerivAt_id' d
    convert (((id.mul_const d).const_sub 1).add (id.pow 2)) using 1
    norm_num
    ring
  have hh := he.sub ((hn.pow 2).const_mul (energy (line starState u d)))
  have shift : HasDerivAt (fun t : ℝ => d+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add d
  have der := hh.scomp_of_eq (0:ℝ) shift (add_zero d).symm
  unfold response objective
  simp_rw [shift_line]
  erw [der.deriv]
  simp only [close,h d,smul_eq_mul]
  ring

theorem endpoint_link (u : Input) (n : N u = 1) {d : ℝ} (hd : 0 < d)
    (close : N (line starState u d) = 1) {a b : ℝ}
    (m : Multipliers (line starState u d) a b) :
    b*(3-2*d^2)*energy (line starState u d) =
      b*(d^2*Q u-d^4*energy u) - a*d*normalResponse (line starState u d) u := by
  linarith only [congrArg (fun w => b*w) (chord_response u n hd close),
    congrArg (fun w => d*w) (m.2 u)]

/-- Necessary for a strict improvement, even when the objective
    multiplier vanishes. -/
theorem endpoint_test (u : Input) (n : N u = 1) {d : ℝ} (hd : 0 < d)
    (close : N (line starState u d) = 1) {a b : ℝ}
    (m : Multipliers (line starState u d) a b)
    (improve : 0 < energy (line starState u d)) (region : d^2 < 3/2) :
    (b = 0 ∧ ∀ v, normalResponse (line starState u d) v = 0) ∨
    b^2 * (d^2*Q u-d^4*energy u) > a*b*d*normalResponse (line starState u d) u := by
  by_cases z : b = 0
  · have nz : a ≠ 0 := fun e => m.1 (Prod.ext e z)
    refine Or.inl ⟨z,fun v => (mul_eq_zero.mp ?_).resolve_left nz⟩
    simpa only [z,zero_mul,add_zero] using m.2 v
  right
  have pos := mul_pos (mul_pos (sq_pos_of_ne_zero z) (show 0 < 3-2*d^2 by linarith)) improve
  linarith only [pos,congrArg (fun w => b*w) (endpoint_link u n hd close m)]

end Connect
#check Connect.shift_line
#print axioms Connect.shift_line
#check Connect.chord_response
#print axioms Connect.chord_response
#check Connect.endpoint_link
#print axioms Connect.endpoint_link
#check Connect.endpoint_test
#print axioms Connect.endpoint_test
