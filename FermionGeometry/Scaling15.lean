import FermionGeometry.Challenge15
noncomputable section
namespace High15
set_option maxHeartbeats 8500000

theorem chain {a b c d t u v D E F : ℝ} (an : 0 < a) (dn : 0 < D) (en : 0 < E)
    (fn : 0 ≤ F) (e2 : D=a*b-t^2) (e3 : E=c*D-u^2*a) (e4 : F=d*E-v^2*D)
    (X Y Z T : ℝ) :
    0 ≤ a*X^2+b*Y^2+c*Z^2+d*T^2-2*(t*X*Y+u*Y*Z+v*Z*T) := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < a*D*E by positivity)
  have id : a*D*E*(a*X^2+b*Y^2+c*Z^2+d*T^2-2*(t*X*Y+u*Y*Z+v*Z*T)) =
      D*E*(a*X-t*Y)^2+E*(D*Y-a*u*Z)^2+a*(E*Z-D*v*T)^2+a*D*F*T^2 := by
    linarith only [congrArg (fun x => D*E*Y^2*x) e2,
      congrArg (fun x => a*E*Z^2*x) e3,congrArg (fun x => a*D*T^2*x) e4]
  rw [id]
  positivity

def minor2 (w : ℝ) := 0.1694*(4*0.0982)-0.1507^2*(1-w^2/2)
def minor3 (w : ℝ) := 2*0.27145*minor2 w-(0.28*w)^2*0.1694
def minor4 (w : ℝ) := (3*0.1263-2*0.0482*w)*minor3 w-0.4079^2*(1-w^2/2)*minor2 w

theorem fourth (w : ℝ) : 0.000009 < minor4 w := by
  unfold minor4 minor3 minor2
  linarith only [sq_nonneg ((w-0.858)^2+
    ((19640312980822061/5000000000000000000)/(2*(37786260584809/40000000000000000)))*(w-0.858)),
    sq_nonneg (w-0.861),sq_nonneg (w-0.858)]

theorem directional {l w : ℝ} (n : l^2+w^2/2=1) (B C D E : ℝ) :
    2*(l*(0.1507*B*E+0.4079*C*D)+w*(0.28*C*E+0.0482*D^2)) ≤
      0.1694*B^2+2*0.27145*C^2+3*0.1263*D^2+4*0.0982*E^2 := by
  have n2 : 0 < minor2 w := by unfold minor2; linarith only [sq_nonneg w]
  have n3 : 0 < minor3 w := by unfold minor3 minor2;linarith only [n,sq_nonneg l]
  have n4 : 0 ≤ minor4 w := by linarith only [fourth w]
  have step := chain (a:=0.1694) (b:=4*0.0982) (c:=2*0.27145)
    (d:=3*0.1263-2*0.0482*w) (t:=0.1507*l) (u:=0.28*w) (v:=0.4079*l)
    (by norm_num) n2 n3 n4 (by unfold minor2;linarith only [n]) rfl
    (by unfold minor4;linarith only [congrArg (fun x => x*minor2 w) n]) B E C D
  linarith only [step]

theorem from_support {p q M : ℝ} (h : ∀ l w : ℝ, l^2+w^2/2=1 → 2*(l*p+w*q) ≤ M) :
    p^2+2*q^2 ≤ M^2/4 := by
  have pn : 0 ≤ p^2+2*q^2 := by positivity
  rcases pn.eq_or_lt with e|e
  · rw [← e];positivity
  let t := Real.sqrt (p^2+2*q^2)
  have tp : 0 < t := Real.sqrt_pos.mpr e
  have t2 : t^2=p^2+2*q^2 := Real.sq_sqrt pn
  have unit : (p/t)^2+(2*q/t)^2/2=1 := by
    field_simp
    linarith only [t2]
  have d : p/t*p+2*q/t*q=t := by field_simp;linarith only [t2]
  have b := h _ _ unit
  rw [d] at b
  linarith only [t2,pow_le_pow_left₀ (by positivity) b 2]

-- Simultaneous real rescalings in the relaxed model, with the two
-- middle summands parallel, and the two lower summands parallel.
theorem all_scales (B C D E : ℝ) :
    (0.1507*B*E+0.4079*C*D)^2+2*(0.28*C*E+0.0482*D^2)^2 ≤
      (0.1694*B^2+2*0.27145*C^2+3*0.1263*D^2+4*0.0982*E^2)^2/4 :=
  from_support (fun _ _ h => directional h B C D E)

end High15
