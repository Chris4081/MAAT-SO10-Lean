import Sharper
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6200000

def t (x : Input) (i : Orb) := CPair.occ (load x) i
def w (x : Input) (i : Orb) := CPair.inc (load x) i
def h (x : Input) (i : Orb) :=
  ∑ A : Finset Orb, if i ∈ A then ‖load x A‖^2 * (occSum x A - 56/27) else 0
def axisDir (x : Input) (i : Orb) : Input :=
  fun j => if i ∈ (numbering j).val then x j else 0
def Diag (x : Input) : Prop := ∑ i, t x i ^ 2 = 56/27
def Eqns (x : Input) (k : ℝ) : Prop :=
  ∀ i : Orb, (9-k)*h x i = 9*t x i*W x - 9/2*w x i

theorem axisLoad (x : Input) (i : Orb) (A : Finset Orb) (r : ℝ) :
    load (line x (axisDir x i) r) A =
      load x A + r • (if i ∈ A then load x A else 0) := by
  by_cases a : A.card = 4
  · rw [load_at _ ⟨A,a⟩,load_at x ⟨A,a⟩,line,axisDir,Equiv.apply_symm_apply,Complex.real_smul]
  · simp [load_grade _ A a]

end Ten
#check Ten.axisLoad
#print axioms Ten.axisLoad
