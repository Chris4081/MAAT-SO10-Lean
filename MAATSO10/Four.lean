import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! Increasing components as in fields.py, 0-based axes. Ordered-pair sums carry
the factors 1/2 for each internal antisymmetric pair. No quotient by a gauge group. -/
noncomputable section
namespace MAAT

abbrev Axis := Fin 10
abbrev Blade := {s : Finset Axis // s.card = 4}
abbrev Four := Blade → ℝ
abbrev PairIx := Axis × Axis
abbrev Tri := Axis × PairIx
abbrev Tensor := PairIx → PairIx → ℝ

theorem blade_card : Fintype.card Blade = 210 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]
  decide

theorem rank_four : Module.finrank ℝ Four = 210 := by
  rw [Module.finrank_pi, blade_card]

def cmp (i j : Axis) : ℤ := if i < j then 1 else if j < i then -1 else 0
def sgn4 (a b c d : Axis) : ℤ :=
  cmp a b * cmp a c * cmp a d * cmp b c * cmp b d * cmp c d

def pick (X : Four) (s : Finset Axis) : ℝ :=
  if h : s.card = 4 then X ⟨s,h⟩ else 0

def e (X : Four) (a b c d : Axis) : ℝ :=
  (sgn4 a b c d : ℝ) * pick X {a,b,c,d}

theorem cmp_flip (i j : Axis) : cmp j i = -cmp i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [cmp, h, not_lt_of_ge h.le]
  · simp [cmp, h]
  · simp [cmp, h, not_lt_of_ge h.le]

theorem flip₁ (x : Four) (a b c d : Axis) :
    e x b a c d = -e x a b c d := by
  unfold e sgn4
  rw [cmp_flip a b, Finset.insert_comm b a]
  push_cast
  ring

theorem flip₂ (x : Four) (a b c d : Axis) :
    e x a c b d = -e x a b c d := by
  unfold e sgn4
  rw [cmp_flip b c, Finset.insert_comm c b]
  push_cast
  ring

theorem flip₃ (x : Four) (a b c d : Axis) :
    e x a b d c = -e x a b c d := by
  unfold e sgn4
  rw [cmp_flip c d, Finset.pair_comm d c]
  push_cast
  ring

theorem pair_swap (x : Four) (a b c d : Axis) :
    e x c d a b = e x a b c d := by
  rw [flip₂ x c a d b, flip₁ x a c d b, flip₃ x a c b d, flip₂ x a b c d]
  ring

def Q (X : Four) : Tensor := fun i j => e X i.1 i.2 j.1 j.2
theorem Q_symm (X : Four) (p q : PairIx) : Q X p q = Q X q p :=
  pair_swap X q.1 q.2 p.1 p.2

def gram {α β : Type} [Fintype β] (A : α → β → ℝ) (i j : α) : ℝ :=
  ∑ k, A i k * A j k

def sqNorm {α β : Type} [Fintype α] [Fintype β] (A : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

def N (X : Four) : ℝ := sqNorm (Q X) / 24
def C (X : Four) : ℝ := (∑ i, ∑ j, gram (Q X) i j * Q X i j) / 8
def tr4 (X : Four) : ℝ := sqNorm (gram (Q X)) / 16
def P (X : Four) : ℝ := 6*N X ^2 - tr4 X
def slices (X : Four) : Axis → Tri → ℝ := fun i t => e X i t.1 t.2.1 t.2.2
def T (X : Four) (i j : Axis) : ℝ := gram (slices X) i j / 6
def D (X : Four) : ℝ := 4*N X ^2 - sqNorm (T X)
def V (v a b l : ℝ) (X : Four) := l*(N X-v^2)^2+a*P X+b*v*C X
def Vhat (v a b l K : ℝ) (X : Four) := V v a b l X + (K/v^2)*(C X)^2

def Conditions (v a b l : ℝ) : Prop :=
  0 < v ∧ 0 < a ∧ 0 < l ∧ Real.sqrt 14/4 < |b|/a ∧ |b|/a < 8/3

theorem e_smul (t : ℝ) (X : Four) (a b c d : Axis) :
    e (t • X) a b c d = t * e X a b c d := by
  unfold e pick
  split <;> simp [mul_left_comm]

theorem Q_scale (t : ℝ) (X : Four) : Q (t • X) = fun p q => t * Q X p q := by
  funext p q
  exact e_smul _ _ _ _ _ _

theorem gram_scale {α β : Type} [Fintype β] (t : ℝ) (A : α → β → ℝ) :
    gram (fun i j => t * A i j) = fun i j => t^2 * gram A i j := by
  funext i j
  simp only [gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem sqNorm_scale {α β : Type} [Fintype α] [Fintype β] (t : ℝ) (A : α → β → ℝ) :
    sqNorm (fun i j => t * A i j) = t^2 * sqNorm A := by
  simp only [sqNorm, mul_pow, Finset.mul_sum]

theorem N_scale (t : ℝ) (X : Four) : N (t • X) = t^2 * N X := by
  rw [N, N, Q_scale, sqNorm_scale]; ring

theorem C_scale (t : ℝ) (X : Four) : C (t • X) = t^3 * C X := by
  unfold C
  rw [Q_scale, gram_scale, ← mul_div_assoc]
  simp only [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem P_scale (t : ℝ) (X : Four) : P (t • X) = t^4 * P X := by
  unfold P tr4
  rw [N_scale, Q_scale, gram_scale, sqNorm_scale]
  ring

end MAAT
