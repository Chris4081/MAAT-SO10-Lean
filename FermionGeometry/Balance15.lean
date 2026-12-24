import FermionGeometry.CF15
noncomputable section
namespace High15
set_option maxHeartbeats 5500000

-- Signed projections r,z of 2BE and 2CF onto the direction of their sum.
-- y' bounds the norm after rescaling. This estimate uses no fixed masses.
theorem scaled {r z y y' η I : ℝ} (yn : 0 ≤ y)
    (del : (0.312*r+0.897*z)^2+2*y'^2 ≤ I^2/4)
    (tri : y ≤ y'+0.8339*η) :
    (r+z)^2+y^2 ≤ 1.56*I^2/8 + 3.0894*r^2 + 0.65461*z^2 + 1.93716*η^2 := by
  have p := pow_le_pow_left₀ yn tri 2
  linarith only [p,del,sq_nonneg (0.56*y'-0.8339*η),
    sq_nonneg (2.77*r-z),sq_nonneg r,sq_nonneg z,sq_nonneg η]

-- The B and C variations have zero quadratic term in the tested wedge output.
theorem disc {K A D : ℝ} (q : ∀ t : ℝ, 0 ≤ D+2*t*K+t^2*A)
    (nn : 0 ≤ A) : K^2 ≤ D*A := by
  rcases nn.eq_or_lt with h|h
  · subst A
    by_cases v : K=0
    · simp [v]
    have w := q (-(D+1)/(2*K))
    have ex : 2 * (-(D+1)/(2*K)) * K = -(D+1) := by field_simp
    rw [ex,mul_zero] at w
    linarith
  · have a := q (-K/A)
    field_simp at a
    linarith only [a]

theorem discrBC {D b c k l gap : ℝ} (bc : 0 ≤ b) (cc : 0 ≤ c) (hd : 0 ≤ D)
    (q : ∀ u v : ℝ, 0 ≤ gap+2*(u*k+v*l)+D*(b*u^2+2*c*v^2)) :
    2*c*k^2+b*l^2 ≤ 2*b*c*D*gap := by
  let S := 2*c*k^2+b*l^2
  have p : 0 ≤ S := by unfold S;positivity
  rcases p.eq_or_lt with e|e
  · change S ≤ _
    rw [← e]
    have g : 0 ≤ gap := by simpa using q 0 0
    positivity
  · have h : S^2 ≤ gap*(2*b*c*D*S) := by
      apply disc _ (by positivity)
      intro t
      have h := q (2*c*k*t) (b*l*t)
      unfold S
      linarith only [h]
    change S ≤ _
    apply le_of_mul_le_mul_right _ e
    linarith only [h]

theorem m_cost {m P Q K : ℝ} (nn : 0 ≤ m) (t : m ≤ P+Q+K) :
    m^2 ≤ 0.89295*(1000/349*P^2+400/109*Q^2+20000/5429*K^2) := by
  linarith only [pow_le_pow_left₀ nn t 2,sq_nonneg (0.2725*P-0.349*Q),
    sq_nonneg (0.27145*P-0.349*K),sq_nonneg (0.27145*Q-0.2725*K)]

-- R=e-U, x=|[JBH]|². Do not equate x with b-h.
theorem be_cost {r e b L R x U u w : ℝ}
    (eu : e=U+R) (xx : u^2=U) (yy : w^2=R)
    {p q : ℝ} (px : p^2=x) (qv : q^2 ≤ L*b-x)
    (proj : r^2 ≤ 4*(u*p+w*q)^2) :
    2.0688*r^2 ≤ 4*(x+2.0688*R)*(2.0688*e+L*b-(x+2.0688*R)) := by
  have k : 0 ≤ x+2.0688*R := by linarith only [px,yy,sq_nonneg p,sq_nonneg w]
  have z : 2.0688*u^2+q^2 ≤ 2.0688*e+L*b-(x+2.0688*R) := by
    linarith only [eu,xx,qv]
  have m : (x+2.0688*R)*(2.0688*u^2+q^2) =
      2.0688*(u*p+w*q)^2+(p*q-2.0688*u*w)^2 := by
    rw [← px,← yy];ring
  linarith only [proj,m,sq_nonneg (p*q-2.0688*u*w),mul_le_mul_of_nonneg_left z k]

end High15
