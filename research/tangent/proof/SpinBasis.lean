import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open Finset
def rot (i j : Orb) (a b : ℂ) : Matrix10 := fun r s =>
  if r = i then if s = i then a else if s = j then b else 0
  else if r = j then if s = i then -conj b else if s = j then conj a else 0
  else if s = r then 1 else 0

def Circle (a b : ℂ) := conj a * a + conj b * b = 1

theorem unit_rot (i j : Orb) (ne : i ≠ j) (a b : ℂ) (u : Circle a b) :
    Unitary16.Unitary (rot i j a b) := by
  intro r s
  by_cases ri : r = i ∨ r = j
  · rw [←sum_subset (subset_univ ({i,j} : Finset Orb)) (by
      intro k _ h
      simp only [mem_insert, mem_singleton, not_or] at h
      rcases ri with rfl|rfl <;> simp [rot,h.1,h.2,Ne.symm h.1,Ne.symm h.2])]
    rw [sum_insert (by simpa using ne),sum_singleton]
    unfold Circle at u
    by_cases si : s = i
    · subst s
      rcases ri with rfl|rfl <;> simp [rot,ne,Ne.symm ne] at * <;> first | linear_combination u | ring
    by_cases sj : s = j
    · subst s
      rcases ri with rfl|rfl <;> simp [rot,ne,Ne.symm ne] at * <;> first | linear_combination u | ring
    rcases ri with rfl|rfl <;> simp [rot,Ne.symm ne,si,sj,Ne.symm si,Ne.symm sj]
  push Not at ri
  rw [sum_eq_single r]
  · simp [rot,ri.1,ri.2,eq_comm (a:=s) (b:=r)]
  · intro k _ h
    simp [rot,ri.1,ri.2, Ne.symm h]
  · simp

theorem choices (i j : Orb) (a b : ℂ) (r s : Orb) (n : rot i j a b r s ≠ 0) :
    s = r ∨ (r = i ∧ s = j) ∨ (r = j ∧ s = i) := by
  unfold rot at n
  split_ifs at n <;> grind

def flip4 (i j : Orb) (v : Four) : Four := Equiv.swap i j ∘ v

theorem stay_flip (i j : Orb) (a b : ℂ) (v w : Four) (hv : Function.Injective v) (hw : Function.Injective w)
    (h : (∏ k, rot i j a b (v k) (w k)) ≠ 0) :
    w = v ∨ w = flip4 i j v := by
  have t (k : I) := choices i j a b (v k) (w k)
    (fun z => h (prod_eq_zero (mem_univ k) z))
  by_cases e : w = v
  · exact Or.inl e
  right
  obtain ⟨l,d⟩ : ∃ l, w l ≠ v l := not_forall.mp (mt funext e)
  funext k
  have u := t k
  have u' := t l
  have same := @hv k l
  have inj := @hw k l
  simp only [flip4,Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> grind

end BasisF
#check BasisF.unit_rot
#print axioms BasisF.unit_rot
#check BasisF.choices
#print axioms BasisF.choices
#check BasisF.stay_flip
#print axioms BasisF.stay_flip
