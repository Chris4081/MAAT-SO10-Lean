import Coupled

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Conditional cost after an arbitrary first change of basis.
    This includes overlapping and disjoint planes and all complex phases. -/
def Linked (x : Input) :=
  ∀ U : Matrix10, Unitary16.Unitary U → ∀ i j : Orb, i < j →
    let y := Cut16.move U x
    let g := 2*(oneMass y-oneMass x)
    ∃ A B C D E : ℝ, Profile y i j A B C D E ∧ guard g A B C D E ∧
      ∀ u v : ℝ, (D*u+E*v)^2 ≤ ((A+g)*u^2+2*B*u*v+(C+g)*v^2)*g

theorem linked_iff (x : Input) : Linked x ↔ LeastFrame x := by
  constructor
  · intro l U hu
    obtain ⟨A,B,C,D,E,_,h,_⟩ := l U hu 0 1 (by decide)
    linarith only [(trade _ _ _ _ _ _ h).1]
  intro m U hu i j ij y g
  obtain ⟨A,B,C,D,E,p⟩ := profile_exists y i j ij.ne
  have h := after_change x m U hu i j ij.ne A B C D E p
  exact ⟨A,B,C,D,E,p,h,fun u v => ((trade g _ _ _ _ _ h).2 u v).2⟩

/-- A finite family of two-step tests with continuous rotation parameters. -/
def TwoSteps (x : Input) :=
  ∀ i j : Orb, i < j → ∀ a b : ℂ, Circle a b → ∀ r s : Orb, r < s →
    let y := turn x i j a b
    ∀ A B C D E : ℝ, Profile y r s A B C D E →
      guard (2*(oneMass y-oneMass x)) A B C D E

theorem two_iff (x : Input) : TwoSteps x ↔
    ∀ i j : Orb, i < j → ∀ a b : ℂ, Circle a b → ∀ r s : Orb, r < s →
      ∀ c d : ℂ, Circle c d → oneMass x ≤ oneMass (turn (turn x i j a b) r s c d) := by
  constructor
  · intro h i j ij a b u r s rs
    obtain ⟨A,B,C,D,E,p⟩ := profile_exists (turn x i j a b) r s rs.ne
    exact (shift_test _ _ _ _ _ _ _ _ _ p).mpr (h i j ij a b u r s rs A B C D E p)
  intro h i j ij a b u r s rs y A B C D E p
  exact (shift_test _ _ _ _ _ _ _ _ _ p).mp (h i j ij a b u r s rs)

theorem at_minimum (x : Input) (m : LeastFrame x) : TwoSteps x :=
  fun i j ij a b h r s rs => after_change x m _ (unit_rot i j ij.ne a b h) r s rs.ne

theorem inherits (x : Input) (h : TwoSteps x) (i j : Orb) (ij : i < j) :
    ∃ A B C D E : ℝ, Profile x i j A B C D E ∧ test A B C D E := by
  obtain ⟨A,B,C,D,E,p⟩ := profile_exists x i j ij.ne
  refine ⟨A,B,C,D,E,p,(one_plane _ _ _ _ _ _ _ _ p).mp ?_⟩
  have l := (two_iff x).mp h i j ij 1 0 (by simp [Circle]) i j ij
  rw [turn_zero x i j ij.ne] at l
  exact l

theorem flat_first (x : Input) (h : TwoSteps x) (i j : Orb) (ij : i < j)
    (a b : ℂ) (u : Circle a b) (f : oneMass (turn x i j a b) = oneMass x)
    (r s : Orb) (rs : r < s) :
    let y := turn x i j a b
    ∀ A B C D E : ℝ, Profile y r s A B C D E → test A B C D E := by
  intro y A B C D E p
  exact (one_plane _ _ _ _ _ _ _ _ p).mp (by
    unfold y;rw [f];exact (two_iff x).mp h i j ij a b u r s rs)

theorem mixed_budget (x : Input) (h : TwoSteps x) (i j : Orb) (ij : i < j)
    (a b : ℂ) (u : Circle a b) (r s : Orb) (rs : r < s)
    (A B C : ℝ) (p : Profile x i j A B C 0 0) :
    let y := turn x i j a b
    let g := A*(nx a b)^2+2*B*nx a b*ny a b+C*(ny a b)^2
    ∀ L M N' P Q : ℝ, Profile y r s L M N' P Q →
      ∀ z w : ℝ, (P*z+Q*w)^2 ≤ ((L+g)*z^2+2*M*z*w+(N'+g)*w^2)*g := by
  intro y g L M N' P Q t z w
  have e : 2*(oneMass y-oneMass x) = g := by simpa [quad,g,y] using p a b u
  rw [←e]
  exact ((trade _ _ _ _ _ _ (h i j ij a b u r s rs L M N' P Q t)).2 z w).2

end BasisF
#check BasisF.linked_iff
#print axioms BasisF.linked_iff
#check BasisF.two_iff
#print axioms BasisF.two_iff
#check BasisF.at_minimum
#print axioms BasisF.at_minimum
#check BasisF.inherits
#print axioms BasisF.inherits
#check BasisF.flat_first
#print axioms BasisF.flat_first
#check BasisF.mixed_budget
#print axioms BasisF.mixed_budget
