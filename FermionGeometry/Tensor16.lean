import FermionGeometry.Shuffle16
/-! Normalized ordered tensors. The exterior square uses one signed contribution
    per (4,4)-shuffle and the tensor normalization factor 1/√70. -/
noncomputable section
namespace Purity16
open Equiv Finset Function
open scoped ComplexConjugate
set_option maxHeartbeats 4800000
abbrev Orb := Fin 10
abbrev Four := I → Orb
abbrev Eight := Slots → Orb
abbrev State := Four → ℂ

def eps {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ)
def Alternating (ψ : State) : Prop :=
  ∀ (x : Four) (σ : Perm I), ψ (x ∘ σ) = eps σ * ψ x
def normalized (ψ : State) : Prop := ∑ x, ‖ψ x‖^2 = 1

def copies (ψ : State) (x : Eight) := ψ (x ∘ Sum.inl) * ψ (x ∘ Sum.inr)
def term (ψ : State) (x : Eight) (σ : Perm Slots) :=
  eps σ * copies ψ (x ∘ σ)
def antisym (ψ : State) (x : Eight) := ∑ s ∈ choices, term ψ x (rep s)
def wedgeSq (ψ : State) : ℝ := (∑ x, ‖antisym ψ x‖^2) / 70
def overlap (ψ : State) (σ : Perm Slots) : ℂ :=
  ∑ x, conj (copies ψ x) * copies ψ (x ∘ σ)

theorem eps_mul {α : Type} [Fintype α] [DecidableEq α] (a b : Perm α) :
    eps (a*b) = eps a * eps b := by simp [eps]
theorem eps_sq {α : Type} [Fintype α] [DecidableEq α] (a : Perm α) :
    eps a * eps a = 1 := by
  rcases Int.units_eq_one_or (Perm.sign a) with h|h <;> simp [eps,h]
theorem eps_conj {α : Type} [Fintype α] [DecidableEq α] (a : Perm α) :
    conj (eps a) = eps a := by simp [eps]

variable {ψ : State}
theorem copies_alt (h : Alternating ψ) (x : Eight) (a b : Perm I) :
    copies ψ (x ∘ a.sumCongr b) = eps (a.sumCongr b) * copies ψ x := by
  have e : eps (a.sumCongr b) = eps a * eps b := by
    simp [eps,Perm.sign_sumCongr]
  change ψ ((x ∘ Sum.inl) ∘ a) * ψ ((x ∘ Sum.inr) ∘ b) = _
  rw [h,h,e,copies];ring

theorem term_same (h : Alternating ψ) (x : Eight) {σ τ : Perm Slots}
    (eq : selected σ = selected τ) : term ψ x σ = term ψ x τ := by
  obtain ⟨a,b,rfl⟩ := same_set σ τ eq
  unfold term
  rw [eps_mul,Perm.coe_mul,← Function.comp_assoc,copies_alt h]
  rw [mul_assoc,← mul_assoc (eps (a.sumCongr b)),eps_sq,one_mul]

theorem antisym_alt (h : Alternating ψ) (x : Eight) (σ : Perm Slots) :
    antisym ψ (x ∘ σ) = eps σ * antisym ψ x := by
  have act (τ : Perm Slots) {s : Finset Slots} (hs : s ∈ choices) :
      s.image τ ∈ choices := by
    rw [choices,mem_powersetCard]
    exact ⟨subset_univ _,(card_image_of_injective _ τ.injective).trans
      (mem_powersetCard.mp hs).2⟩
  unfold antisym
  rw [mul_sum]
  refine sum_bij' (fun s _ => s.image σ) (fun s _ => s.image (σ⁻¹ : Perm Slots))
    (fun _ hs => act σ hs) (fun _ hs => act σ⁻¹ hs) ?_ ?_ ?_
  · intro s _;simp [image_image,Function.comp_def]
  · intro s _;simp [image_image,Function.comp_def]
  · intro s hs
    have e : selected (σ * rep s) = selected (rep (s.image σ)) := by
      rw [rep_selected (act σ hs)]
      suffices selected (σ * rep s) = (selected (rep s)).image σ by
        simpa only [rep_selected hs] using this
      unfold selected
      rw [image_image];rfl
    rw [← term_same h x e]
    unfold term
    rw [eps_mul,Perm.coe_mul,Function.comp_assoc]
    rw [← mul_assoc,← mul_assoc,eps_sq,one_mul]

theorem sum_reindex (σ : Perm Slots) (f : Eight → ℂ) :
    ∑ x : Eight, f (x ∘ σ) = ∑ x, f x := by
  exact (σ.symm.arrowCongr (Equiv.refl Orb)).sum_comp f

theorem norm_identity (h : Alternating ψ) :
    (wedgeSq ψ : ℂ) = ∑ s ∈ choices, eps (rep s) * overlap ψ (rep s) := by
  let L (x : Eight) := conj (copies ψ x) * antisym ψ x
  have oneTerm (σ : Perm Slots) :
      ∑ x : Eight, conj (term ψ x σ) * antisym ψ x = ∑ x : Eight, L x := by
    rw [← sum_reindex σ L]
    apply sum_congr rfl
    intro x _
    unfold L term
    rw [map_mul,eps_conj,antisym_alt h];ring
  have eq : ∑ x : Eight, conj (antisym ψ x) * antisym ψ x = 70 * ∑ x, L x := by
    calc
      _ = ∑ x : Eight, ∑ s ∈ choices, conj (term ψ x (rep s)) * antisym ψ x := by
        apply sum_congr rfl
        intro x _
        rw [← Finset.sum_mul,← map_sum];rfl
      _ = _ := by
        rw [sum_comm]
        simp only [oneTerm,Finset.sum_const,nsmul_eq_mul]
        have c : choices.card = 70 := by decide
        rw [c];norm_num
  have fin : ∑ x, L x = ∑ s ∈ choices, eps (rep s) * overlap ψ (rep s) := by
    unfold L antisym
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    unfold overlap
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold term
    ring
  unfold wedgeSq
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  simp only [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [eq,fin]
  push_cast
  ring

theorem overlap_left (h : Alternating ψ) (a b : Perm I) (σ : Perm Slots) :
    overlap ψ (a.sumCongr b * σ) = eps (a.sumCongr b) * overlap ψ σ := by
  unfold overlap
  rw [← sum_reindex (a.sumCongr b) (fun x => conj (copies ψ x) * copies ψ (x ∘ σ)), mul_sum]
  apply sum_congr rfl
  intro x _
  rw [copies_alt h,map_mul,eps_conj,Perm.coe_mul,Function.comp_assoc]
  simp only [← mul_assoc,eps_sq,one_mul]

theorem norm_reduced (h : Alternating ψ) :
    (wedgeSq ψ : ℂ) = ∑ n ∈ Finset.range 5,
      (Nat.choose 4 n : ℂ)^2 * ((-1)^n * overlap ψ (swaps n)) := by
  rw [norm_identity h,← sum_fiberwise_of_maps_to (t:=Finset.range 5)
    (g:=fun s => s.toRight.card) (fun s _ => by
      have hh := card_le_univ s.toRight
      rw [Fintype.card_fin] at hh
      exact mem_range.mpr (Nat.lt_succ_of_le hh))]
  refine sum_congr rfl ?_
  intro n hn
  have bound : n ≤ 4 := by have := mem_range.mp hn;omega
  rw [← Nat.cast_pow,← count n bound,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro s hs
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  have sg : eps (swaps n) = (-1)^n := by simp [eps,swaps_sign n bound]
  rw [rep,dif_pos hs,← he,eps_mul,overlap_left h,show eps (swaps s.toRight.card) = (-1)^s.toRight.card by rw [he,sg],mul_mul_mul_comm,eps_sq,one_mul]

end Purity16
