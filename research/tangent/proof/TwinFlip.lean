import TwinWords

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open scoped symmDiff

theorem eight (x : Input) (ev : EvenSupport x) {A : Finset Orb} (ha : Word x A)
    (h8 : A.card = 8) (i : Orb) (hi : i ∉ A) : ∃ j, j ≠ i ∧ Twins x i j := by
  have hc : Aᶜ.card = 2 := by rw [Finset.card_compl,h8];rfl
  have ei : i ∈ Aᶜ := Finset.mem_compl.mpr hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (Aᶜ.erase i).card by
    rw [Finset.card_erase_of_mem ei,hc];decide)
  obtain ⟨ne,ej⟩ := Finset.mem_erase.mp hj
  have eq : Aᶜ = {i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ei,ej]
    simp [hc,ne.symm]
  refine ⟨j,ne,?_⟩
  intro D hd
  have hD : D.card = 4 := by by_contra he; exact hd (load_grade x D he)
  have he := orthogonal x ev ha hd
  have t := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm,show D \ A = D ∩ Aᶜ by ext u;simp,eq] at t
  by_cases a : i ∈ D <;> by_cases b : j ∈ D
  · exact iff_of_true a b
  · have e : D ∩ {i,j} = {i} := by
      ext k
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [e,Finset.card_singleton] at t
    omega
  · have e : D ∩ {i,j} = {j} := by
      ext k
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [e,Finset.card_singleton] at t
    omega
  exact iff_of_false a b

theorem separate (x : Input) (cov : Covered x) (i j : Orb) (ne : ¬Twins x i j) :
    ∃ B, Word x B ∧ i ∉ B ∧ j ∈ B := by
  obtain ⟨D,hd,d⟩ := cov j
  by_cases id : i ∈ D
  · unfold Twins at ne
    push Not at ne
    obtain ⟨A,ha,hne⟩ := ne
    by_cases ia : i ∈ A
    · exact ⟨A ∆ D,word_flip x (word_gen x ha) hd,by simp [Finset.mem_symmDiff,id,ia],
        Finset.mem_symmDiff.mpr (.inr ⟨d,fun ja => by tauto⟩)⟩
    exact ⟨A,word_gen x ha,ia,by tauto⟩
  exact ⟨D,word_gen x hd,id,d⟩

open Classical in
def avoid (x : Input) (i : Orb) := Finset.univ.filter fun A => Word x A ∧ i ∉ A

theorem in_avoid (x : Input) (i : Orb) (A : Finset Orb) :
    A ∈ avoid x i ↔ Word x A ∧ i ∉ A := by simp [avoid]

theorem half (x : Input) (cov : Covered x) (i j : Orb) (ne : ¬Twins x i j) :
    2 * (∑ A ∈ avoid x i, if j ∈ A then 1 else 0 : ℕ) = (avoid x i).card := by
  obtain ⟨B,hb,ib,jb⟩ := separate x cov i j ne
  have t (A) (ha : A ∈ avoid x i) : A ∆ B ∈ avoid x i := by
    obtain ⟨h,ia⟩ := (in_avoid ..).mp ha
    exact (in_avoid ..).mpr ⟨word_add x h hb,by simp [Finset.mem_symmDiff,ia,ib]⟩
  have e : (∑ A ∈ avoid x i, if j ∈ A then 1 else 0 : ℕ) =
      ∑ A ∈ avoid x i, if j ∈ A then 0 else 1 := by
    refine Finset.sum_bij (fun A _ => A ∆ B) t ?_ ?_ ?_
    · intro A _ C _ h
      simpa only [symmDiff_symmDiff_cancel_right] using congrArg (fun D => D ∆ B) h
    · exact fun C h => ⟨C ∆ B,t C h,symmDiff_symmDiff_cancel_right B C⟩
    intro A _
    by_cases ja : j ∈ A <;> simp [Finset.mem_symmDiff,ja,jb]
  rw [two_mul]
  conv => lhs; rhs; rw [e]
  rw [←Finset.sum_add_distrib]
  simpa using Finset.sum_congr (s₁:=avoid x i) (f:=fun A =>
      (if j ∈ A then 1 else 0 : ℕ)+(if j ∈ A then 0 else 1)) (g:=fun _ => 1)
    rfl (fun A _ => by by_cases h : j ∈ A <;> simp [h])

end Rest
#check Rest.eight
#print axioms Rest.eight
#check Rest.separate
#print axioms Rest.separate
#check Rest.in_avoid
#print axioms Rest.in_avoid
#check Rest.half
#print axioms Rest.half
