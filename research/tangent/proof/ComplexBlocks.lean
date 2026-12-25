import RealMatrix
import PairEscape

noncomputable section
namespace LinearF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

/-- Four simultaneous swap sectors. For the unrotated weights,
    A,B,C,D are their diagonal bilinear values, not assumed positive.
    U,V are the mixed entries against the last sector. -/
theorem signed_identity (A B C D U V R S T a e u v z w : ℝ)
    (hu : u^2+z^2=1) (hv : v^2+w^2=1) :
    let F := A+B+C+D
    let G := A+z^2*B+w^2*C+z^2*w^2*D+
      2*z*w*u*v*(a*U+e*V)/4+(u*v)^2*(R*a^2+S*e^2+2*T*a*e)/16
    let Y := 16*(A-F)
    2*(G-F) = (-2*(B+D))*(u*w)^2 + (-2*(C+D))*(z*v)^2 +
      (a*U+e*V)*(u*w)*(z*v)+(u*v)^2*(Y+R*a^2+S*e^2+2*T*a*e)/8 := by
  dsimp only
  simp only [mul_pow,show u^2 = 1-z^2 by linarith only [hu],
    show v^2 = 1-w^2 by linarith only [hv]]
  ring

theorem two_angles (A B C D U V R S T a e u v z w : ℝ)
    (hu : u^2+z^2=1) (hv : v^2+w^2=1) (phase : |a|+|e| ≤ 1)
    (ci : 0 ≤ -2*(B+D)) (cj : 0 ≤ -2*(C+D))
    (p : U^2 ≤ 4*(-2*(B+D))*(-2*(C+D))) (q : V^2 ≤ 4*(-2*(B+D))*(-2*(C+D)))
    (Y : ℝ) (hy : Y = 16*(A-(A+B+C+D))) (y : 0 ≤ Y) (r : 0 ≤ Y+R)
    (s : 0 ≤ Y+S) (t : 0 ≤ Y+T) (l : 0 ≤ Y-T) :
    A+B+C+D ≤ A+z^2*B+w^2*C+z^2*w^2*D+
      2*z*w*u*v*(a*U+e*V)/4+(u*v)^2*(R*a^2+S*e^2+2*T*a*e)/16 := by
  subst Y
  exact disjoint_test _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ci cj p q y r s t l phase
    (signed_identity A B C D U V R S T a e u v z w hu hv)

theorem convex_case {ι : Type} [Fintype ι] (m : ι → ι → ℝ) (a : ι → ℝ) (F : ℝ)
    (h : ∀ i j, F ≤ m i j) (p : ∀ i, 0 ≤ a i) (n : ∑ i, a i = 1) :
    F ≤ ∑ i, ∑ j, a i * a j * m i j := by
  have e : (∑ i, ∑ j, a i * a j * F) = F := by
    simp only [← sum_mul,← mul_sum,n,one_mul]
  exact e.ge.trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (p i) (p j)))

/-- Either sign of the central coordinate. Its orientation may be absorbed into v. -/
theorem bad_block (x : Input) (u v w : Params) (d : ℝ) (p : 0 < d)
    (h1 : orbitH x u u = 212*d) (h2 : orbitH x v v = 12*d) (h3 : orbitH x w w = 84*d)
    (h4 : orbitH x u v = 27*d) (h5 : orbitH x u w = 30*d) (h6 : orbitH x v w = 30*d) :
    ¬ Passing x := by
  intro m
  have g := m.2 ((4:ℝ) • u + (-49:ℝ) • v + (16:ℝ) • w)
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,LinearF.symmetric x v u,LinearF.symmetric x w u,LinearF.symmetric x w v] at g
  linarith only [g,p,h1,h2,h3,h4,h5,h6]

end LinearF
#check LinearF.signed_identity
#print axioms LinearF.signed_identity
#check LinearF.two_angles
#print axioms LinearF.two_angles
#check LinearF.convex_case
#print axioms LinearF.convex_case
#check LinearF.bad_block
#print axioms LinearF.bad_block
