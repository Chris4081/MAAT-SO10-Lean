import SymCheck.Global
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Fermion
set_option maxHeartbeats 3000000

theorem unique_counts (a b c d : ℕ) (dim : a+b+c+d=45)
    (tr : 25*a+9*b+c=108) (lo : 1065 ≤ 625*a+81*b+c)
    (hi : 625*a+81*b+c < 1140) :
    a = 1 ∧ b = 5 ∧ c = 38 ∧ d = 1 := by
  have ha : a ≤ 1 := by omega
  interval_cases a <;> omega

-- a,b,c,d count the assigned roots 25,9,1,0, respectively.
theorem moment_gate (p : ℝ) (a b c d : ℕ) (dim : a+b+c+d=45)
    (tr : |(25*a+9*b+c : ℝ)-108| ≤ 1/20)
    (sq : |(625*a+81*b+c : ℝ)-11664*p| ≤ 3)
    (lo : 89/972 ≤ p) (hi : p < 118373/1215000) :
    a = 1 ∧ b = 5 ∧ c = 38 ∧ d = 1 := by
  obtain ⟨l,u⟩ := abs_le.mp tr
  obtain ⟨s,t⟩ := abs_le.mp sq
  have j : 107 < 25*a+9*b+c := by
    exact_mod_cast (show (107:ℝ) < 25*a+9*b+c by linarith)
  have k : 25*a+9*b+c < 109 := by
    exact_mod_cast (show (25*a+9*b+c : ℝ) < 109 by linarith)
  apply unique_counts _ _ _ _ dim (by omega)
  · exact_mod_cast (show (1065:ℝ) ≤ 625*a+81*b+c by linarith)
  · exact_mod_cast (show (625*a+81*b+c : ℝ) < 1140 by linarith)

theorem real_moment_gate (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (lo : 89/972 ≤ p₂ X) (a b c d : ℕ) (dim : a+b+c+d=45)
    (tr : |(25*a+9*b+c : ℝ)-108| ≤ 1/20)
    (sq : |(625*a+81*b+c : ℝ)-11664*p₂ X| ≤ 3) :
    a = 1 ∧ b = 5 ∧ c = 38 ∧ d = 1 :=
  moment_gate _ a b c d dim tr sq lo (full13592 X n p)

theorem real_roots_top (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (lo : 89/972 ≤ p₂ X) (a b c d : ℕ) (dim : a+b+c+d=45)
    (tr : (25*a+9*b+c : ℝ)=108) (sq : (625*a+81*b+c : ℝ)=11664*p₂ X) :
    p₂ X = 89/972 ∧ a=1 ∧ b=5 ∧ c=38 ∧ d=1 := by
  have q := real_moment_gate X n p lo a b c d dim (by rw [tr]; norm_num)
    (by rw [sq];norm_num)
  refine ⟨?_,q⟩
  rcases q with ⟨rfl,rfl,rfl,rfl⟩
  norm_num at sq
  linarith
end MAAT.Fock.Cap.AB
