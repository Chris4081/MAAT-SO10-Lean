import TwoCore

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- The two phases come from independent circles. -/
theorem phase_budget (a b c d : ℝ) (p : a^2+b^2=1) (q : c^2+d^2=1) :
    |a*c|+|b*d| ≤ 1 := by
  rw [abs_mul,abs_mul]
  have e := sq_nonneg (|a|-|c|)
  have g := sq_nonneg (|b|-|d|)
  rw [sub_sq,sq_abs,sq_abs] at e g
  linarith only [e,g,p,q]

theorem blend (a b u v G : ℝ) (p : |a|+|b| ≤ 1)
    (hu : u^2 ≤ G) (hv : v^2 ≤ G) :
    (a*u+b*v)^2 ≤ G := by
  let c := Real.sqrt G
  have e : c^2 = G := Real.sq_sqrt ((sq_nonneg u).trans hu)
  have f : 0 ≤ c := Real.sqrt_nonneg _
  have g : |u| ≤ c := by nlinarith only [sq_abs u,hu,e,f,abs_nonneg u]
  have h : |v| ≤ c := by nlinarith only [sq_abs v,hv,e,f,abs_nonneg v]
  have le : |a*u+b*v| ≤ c := calc
    _ ≤ |a*u|+|b*v| := abs_add_le _ _
    _ ≤ (|a|+|b|)*c := by
      rw [abs_mul,abs_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left g (abs_nonneg a))
        (mul_le_mul_of_nonneg_left h (abs_nonneg b))
    _ ≤ c := mul_le_of_le_one_left f p
  have z := pow_le_pow_left₀ (abs_nonneg _) le 2
  rwa [sq_abs,e] at z

/-- Scalar implication for disjoint planes. The seven input inequalities and
    the identity must be separately realized for a given field. -/
theorem disjoint_test (F G ci cj b d Y R S T a e u v z w : ℝ)
    (pci : 0 ≤ ci) (pcj : 0 ≤ cj) (pb : b^2 ≤ 4*ci*cj) (pd : d^2 ≤ 4*ci*cj)
    (py : 0 ≤ Y) (pr : 0 ≤ Y+R) (ps : 0 ≤ Y+S) (pt : 0 ≤ Y+T) (pn : 0 ≤ Y-T)
    (p : |a|+|e| ≤ 1)
    (eq : 2*(G-F) = ci*(u*w)^2 + cj*(z*v)^2 + (a*b+e*d)*(u*w)*(z*v) +
      (u*v)^2 * (Y+R*a^2+S*e^2+2*T*a*e)/8) : F ≤ G := by
  have h := CloudTwo.cross _ _ _ (u*w) (z*v) pci pcj (blend _ _ _ _ _ p pb pd)
  have k := CloudTwo.diamond _ _ _ _ _ _ py pr ps pt pn p
  linarith only [eq,h,mul_nonneg (sq_nonneg (u*v)) k]

/-- Cartesian expansion of an active rectangle. Opposite corners may
    coexist. Adjacent corners may not. Signs are included in B,C,D. -/
theorem rectangle (A B C D a b c d x y s t : ℝ)
    (p : x^2+y^2=1) (q : s^2+t^2=1)
    (h1 : A*B=0) (h2 : A*C=0) (h3 : B*D=0) (h4 : C*D=0) :
    (a*c*A+b*c*x*B+a*d*s*C+b*d*(x*s-y*t)*D)^2+
    (b*c*y*B+a*d*t*C+b*d*(x*t+y*s)*D)^2 =
    (a*c*A)^2+(b*c*B)^2+(a*d*C)^2+(b*d*D)^2+
       2*a*b*c*d*(x*s*(A*D+B*C)+y*t*(B*C-A*D)) := by
  linear_combination
    (b^2*c^2*B^2+b^2*d^2*D^2*(s^2+t^2))*p+
    (a^2*d^2*C^2+b^2*d^2*D^2)*q+
    2*a*b*c^2*x*h1+2*a^2*c*d*s*h2+2*b^2*c*d*s*(x^2+y^2)*h3+
    2*a*b*d^2*x*(s^2+t^2)*h4

theorem moment (y : ℝ) (h : 26*y^4-577*y^2+1973=0) :
    (2270+90*y^2+4*y^4)/(32+y^2)^2=56/27 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith only [h]

theorem both_triples (a b : ℝ) :
    212*a^2+12*b^2+84*(4*a)^2+2*(27*a*b+30*a*(4*a)+30*b*(4*a)) =
      12*(b+49/4*a)^2 - 19/4*a^2 := by ring

end LinearF
#check LinearF.phase_budget
#print axioms LinearF.phase_budget
#check LinearF.blend
#print axioms LinearF.blend
#check LinearF.disjoint_test
#print axioms LinearF.disjoint_test
#check LinearF.rectangle
#print axioms LinearF.rectangle
#check LinearF.moment
#print axioms LinearF.moment
#check LinearF.both_triples
#print axioms LinearF.both_triples
