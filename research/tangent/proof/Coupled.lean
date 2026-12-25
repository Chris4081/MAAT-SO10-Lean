import PairResponse

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- The extra diagonal shift restores the cost paid in earlier rotations. -/
def guard (g A B C D E : ℝ) :=
  ∀ u v w : ℝ, 0 ≤ quad A B C D E u v w + g*(u^2+v^2+w^2)

theorem shift_test (y : Input) (i j : Orb) (A B C D E b0 : ℝ)
    (p : Profile y i j A B C D E) :
    (∀ a b : ℂ, Circle a b → b0 ≤ oneMass (turn y i j a b)) ↔
      guard (2*(oneMass y-b0)) A B C D E := by
  constructor
  · intro l u v w
    let m := u^2+v^2+w^2
    have m0 : 0 ≤ m := by unfold m; positivity
    rcases m0.eq_or_lt with z|z
    · unfold m at z
      have uu : u = 0 := by nlinarith [sq_nonneg v,sq_nonneg w]
      have vv : v = 0 := by nlinarith [sq_nonneg u,sq_nonneg w]
      have ww : w = 0 := by nlinarith [sq_nonneg u,sq_nonneg v]
      simp [quad,uu,vv,ww]
    let r := Real.sqrt m
    have hr : 0 < r := Real.sqrt_pos.mpr z
    have hr2 : r^2=u^2+v^2+w^2 := Real.sq_sqrt z.le
    obtain ⟨a,b,c,h1,h2,h3⟩ := full_sphere (u/r) (v/r) (w/r) (by
      rw [div_pow,div_pow,div_pow,←add_div,←add_div,hr2,div_self z.ne'])
    have f := p a b c
    rw [h1,h2,h3] at f
    have g : 0 ≤ quad A B C D E (u/r) (v/r) (w/r)+2*(oneMass y-b0) := by
      linarith only [f,l a b c]
    have eq : quad A B C D E (u/r) (v/r) (w/r)*r^2 = quad A B C D E u v w := by
      unfold quad;field_simp
    have k := mul_nonneg g (sq_nonneg r)
    rwa [add_mul,eq,hr2] at k
  intro l a b h
  have t := l (nx a b) (ny a b) (nz a b)
  rw [on_sphere a b h, ←p a b h] at t
  linarith only [t]

theorem one_plane (y : Input) (i j : Orb) (A B C D E : ℝ)
    (p : Profile y i j A B C D E) :
    (∀ a b : ℂ, Circle a b → oneMass y ≤ oneMass (turn y i j a b)) ↔ test A B C D E := by
  rw [← check_block]
  constructor
  · intro l u v w s
    obtain ⟨a,b,c,rfl,rfl,rfl⟩ := full_sphere _ _ _ s
    rw [←p a b c]
    linarith only [l a b c]
  intro l a b h
  have t := l _ _ _ (on_sphere a b h)
  rw [←p a b h] at t
  linarith only [t]

theorem trade (g A B C D E : ℝ) (h : guard g A B C D E) :
    0 ≤ g ∧ ∀ u v : ℝ, 0 ≤ (A+g)*u^2+2*B*u*v+(C+g)*v^2 ∧
      (D*u+E*v)^2 ≤ ((A+g)*u^2+2*B*u*v+(C+g)*v^2)*g := by
  have k (u v : ℝ) := (discriminant ((A+g)*u^2+2*B*u*v+(C+g)*v^2) (D*u+E*v) g).mp
    (by
      intro t w
      have l := h (u*t) (v*t) w
      unfold quad at l
      linarith only [l])
  exact ⟨(k 0 0).2.1,fun u v => ⟨(k u v).1,(k u v).2.2⟩⟩

theorem after_change (x : Input) (h : LeastFrame x) (U : Matrix10) (hu : Unitary16.Unitary U)
    (i j : Orb) (ne : i ≠ j) :
    let y := Cut16.move U x
    ∀ A B C D E : ℝ, Profile y i j A B C D E →
      guard (2*(oneMass y-oneMass x)) A B C D E := by
  intro y A B C D E p
  apply (shift_test _ _ _ _ _ _ _ _ _ p).mp
  intro a b c
  have t := h (comp (rot i j a b) U) (comp_unitary _ _ (unit_rot _ _ ne a b c) hu)
  rw [move_comp] at t
  exact t

theorem all_planes (x : Input) (h : LeastFrame x) (i j : Orb) (ne : i ≠ j) :
    ∃ A B C D E : ℝ, Profile x i j A B C D E ∧ test A B C D E := by
  obtain ⟨A,B,C,D,E,p⟩ := profile_exists x i j ne
  exact ⟨A,B,C,D,E,p,(one_plane _ _ _ _ _ _ _ _ p).mp
    (fun a b c => h _ (unit_rot i j ne a b c))⟩

end BasisF
#check BasisF.shift_test
#print axioms BasisF.shift_test
#check BasisF.one_plane
#print axioms BasisF.one_plane
#check BasisF.trade
#print axioms BasisF.trade
#check BasisF.after_change
#print axioms BasisF.after_change
#check BasisF.all_planes
#print axioms BasisF.all_planes
