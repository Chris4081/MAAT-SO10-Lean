import SingleMain
import Connect.Closest
import Joint.Maximum
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

def term (x : Input) (e : Blade × Blade) : ℝ :=
  if (e.1 ∩ e.2).card = 1 then ‖load x e.1‖^2 * ‖load x e.2‖^2 else 0

def oneMass (x : Input) := ∑ e, term x e

theorem one_nonneg (x : Input) (e : Blade × Blade) : 0 ≤ term x e := by
  unfold term
  split <;> positivity

theorem any_term {ι : Type} [Fintype ι] (f : ι → ℝ) (n : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  rw [Finset.sum_pos_iff_of_nonneg (fun e _ => n e)]
  simp

theorem one_pos (x : Input) : 0 < oneMass x ↔ Meet x 1 := by
  unfold oneMass
  rw [any_term _ (one_nonneg x)]
  constructor
  · rintro ⟨⟨A,B⟩,h⟩
    simp only [term] at h
    split at h
    · exact ⟨A,B,fun v => by simp [v] at h,fun v => by simp [v] at h,by assumption⟩
    exact (lt_irrefl _ h).elim
  rintro ⟨A,B,a,b,w⟩
  refine ⟨(A,B),?_⟩
  simp only [term,if_pos w]
  exact mul_pos (pow_pos (norm_pos_iff.mpr a) _) (pow_pos (norm_pos_iff.mpr b) _)

theorem one_zero (x : Input) : oneMass x = 0 ↔ ¬ Meet x 1 := by
  have n : 0 ≤ oneMass x := Finset.sum_nonneg fun e _ => one_nonneg x e
  rw [←one_pos,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h n⟩

theorem one_continuous : Continuous oneMass := by
  have c (A : Blade) : Continuous (fun x : Input => load x A) := by
    change Continuous (fun x : Input => if h : A.card = 4 then x (numbering.symm ⟨A,h⟩) else 0)
    by_cases h : A.card = 4
    · simp only [dif_pos h]
      exact continuous_apply _
    simp only [dif_neg h]
    exact continuous_const
  apply continuous_finset_sum
  intro e _
  by_cases h : (e.1 ∩ e.2).card = 1
  · simp only [term,if_pos h]
    exact ((c _).norm.pow 2).mul ((c _).norm.pow 2)
  simp only [term,if_neg h]
  exact continuous_const

theorem minimize (x : Input) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ ∀ V : Matrix10, Unitary16.Unitary V →
      oneMass (Cut16.move U x) ≤ oneMass (Cut16.move V x) := by
  have c : Continuous (fun U : Matrix10 => Cut16.move U x) := continuous_pi (moves_continuous x)
  have cm := one_continuous.comp c
  simp only [Function.comp_def] at cm
  obtain ⟨U,hu,h⟩ := unitary_compact.exists_isMinOn
    ⟨AffineAttainment.idFrame,AffineAttainment.id_unitary⟩ cm.continuousOn
  refine ⟨U,hu,?_⟩
  exact fun V hv => h (show V ∈ {T : Matrix10 | Unitary16.Unitary T} from hv)

theorem uniform (t : ℝ) (ht : 89 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Input, N x = 1 → P₁ x = 7/54 → t ≤ 972*P₂ x → δ ≤ oneMass x := by
  let K := PairLift.fields ∩ {x : Input | t ≤ 972*P₂ x}
  have c : Continuous P₂ := PairLift.continuous_purity 2
  have k : IsCompact K := PairLift.compact.inter_right
    (isClosed_le continuous_const (continuous_const.mul c))
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,m⟩ := k.exists_isMinOn h one_continuous.continuousOn
    have meet : Meet x 1 := by
      by_contra v
      exact (ht.trans_le hx.2).not_ge (no_single_bound _ hx.1.1 hx.1.2 v)
    exact ⟨_,(one_pos x).mpr meet,fun _ n p q => m ⟨⟨n,p⟩,q⟩⟩
  exact ⟨1,by norm_num,fun x n p q => (h ⟨x,⟨n,p⟩,q⟩).elim⟩

theorem tensor_gap (t : ℝ) (ht : 89 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : State, Alternating ψ → normalized ψ → p₁ ψ = 7/54 →
      t ≤ 972*p₂ ψ → ∀ U : Matrix10, Unitary16.Unitary U →
      δ ≤ oneMass (Cut16.move U (compress ψ)) := by
  obtain ⟨δ,d,h⟩ := uniform t ht
  refine ⟨δ,d,?_⟩
  intro ψ a n p q U hu
  obtain ⟨nx,px,e⟩ := transport ψ a n p U hu
  exact h _ nx px (by rw [e];exact q)

theorem tensor_pair_gap (t : ℝ) (ht : 89 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : State, Alternating ψ → normalized ψ → p₁ ψ = 7/54 →
      t ≤ 972*p₂ ψ → ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧ ε ≤ ‖load x A‖^2 * ‖load x B‖^2 := by
  obtain ⟨δ,d,h⟩ := tensor_gap t ht
  let s : Finset (Blade × Blade) := Finset.univ
  have ns : s.Nonempty := Finset.univ_nonempty
  have cn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ns
  have z : 0 < δ / (s.card : ℝ) := div_pos d cn
  refine ⟨_,z,?_⟩
  intro ψ a n p q U hu x
  have g : (∑ _e ∈ s, δ / (s.card : ℝ)) ≤ ∑ e ∈ s, term x e := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ cn.ne']
    exact h ψ a n p q U hu
  obtain ⟨⟨A,B⟩,_,l⟩ := Finset.exists_le_of_sum_le ns g
  simp only [term] at l
  split at l
  · exact ⟨A,B,by assumption,l⟩
  exact (z.not_ge l).elim

theorem zero_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Ten.Maximal x ∧ oneMass x = 0 := by
  rw [Rest.parity_iff]
  constructor
  · rintro ⟨x,n,p,m,e⟩
    refine ⟨x,n,p,m,(one_zero x).mpr ?_⟩
    rintro ⟨A,B,a,b,h⟩
    have u := e A B a b
    rw [h] at u
    norm_num at u
  rintro ⟨x,n,p,m,e⟩
  have l := m starState star_data.1.1 star_data.1.2.1
  exact ⟨x,n,p,m,even_above _ n p ((one_zero x).mp e) (by linarith only [l,star_data.2])⟩

end Single
#check Single.one_nonneg
#print axioms Single.one_nonneg
#check Single.any_term
#print axioms Single.any_term
#check Single.one_pos
#print axioms Single.one_pos
#check Single.one_zero
#print axioms Single.one_zero
#check Single.one_continuous
#print axioms Single.one_continuous
#check Single.minimize
#print axioms Single.minimize
#check Single.uniform
#print axioms Single.uniform
#check Single.tensor_gap
#print axioms Single.tensor_gap
#check Single.tensor_pair_gap
#print axioms Single.tensor_pair_gap
#check Single.zero_iff
#print axioms Single.zero_iff
