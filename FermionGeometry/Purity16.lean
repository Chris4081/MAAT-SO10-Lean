import FermionGeometry.Tensor16
/-! Partial traces and the exact four-fermion purity identity. -/
noncomputable section
namespace Purity16
open Equiv Finset Function
open scoped ComplexConjugate
set_option maxHeartbeats 5500000
abbrev First (n : ℕ) := {i : I // i.val < n} → Orb
abbrev Last (n : ℕ) := {i : I // ¬ i.val < n} → Orb
def cut (n : ℕ) : Four ≃ First n × Last n :=
  (((sumCompl (fun i : I => i.val < n)).symm).arrowCongr (Equiv.refl Orb)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def amp (ψ : State) (n : ℕ) (a : First n) (k : Last n) :=
  ψ ((cut n).symm (a,k))

def gamma (ψ : State) (n : ℕ) : Matrix (First n) (First n) ℂ :=
  fun a b => ∑ k, amp ψ n a k * conj (amp ψ n b k)
def purity (ψ : State) (n : ℕ) : ℝ := ((gamma ψ n * gamma ψ n).trace).re
abbrev p₁ (ψ : State) := purity ψ 1
abbrev p₂ (ψ : State) := purity ψ 2
variable {ψ : State}

theorem flattening (n : ℕ) (x : Four) :
    amp ψ n (cut n x).1 (cut n x).2 = ψ x := by
  unfold amp
  rw [Prod.mk.eta,Equiv.symm_apply_apply]

theorem trace_one (h : normalized ψ) (n : ℕ) : (gamma ψ n).trace = 1 := by
  have hn : ∑ x, (‖ψ x‖^2 : ℝ) = 1 := h
  have ht := congrArg (fun r : ℝ => (r : ℂ)) hn
  change ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 at ht
  rw [Complex.ofReal_sum] at ht
  rw [← ht,← (cut n).symm.sum_comp,Fintype.sum_prod_type,Matrix.trace]
  simp only [Matrix.diag_apply,gamma,amp,Complex.mul_conj,Complex.sq_norm]

theorem swap_trace (ψ : State) (n : ℕ) (hn : n ≤ 4) :
    overlap ψ (swaps n) = (gamma ψ n * gamma ψ n).trace := by
  let f (z : (First n × Last n) × First n × Last n) : ℂ :=
    conj (amp ψ n z.1.1 z.1.2 * amp ψ n z.2.1 z.2.2) *
      (amp ψ n z.2.1 z.1.2 * amp ψ n z.1.1 z.2.2)
  let e := (Equiv.sumArrowEquivProdArrow I I Orb).trans ((cut n).prodCongr (cut n))
  calc
    _ = ∑ x : Eight, f (e x) := by
      unfold overlap
      refine sum_congr rfl ?_
      intro x _
      let a : Four := x ∘ Sum.inl
      let b : Four := x ∘ Sum.inr
      have l : cut n ((x ∘ swaps n) ∘ Sum.inl) = ((cut n b).1,(cut n a).2) := by
        apply Prod.ext
        · funext i
          change x (swaps n (.inl i.val)) = x (.inr i.val)
          rw [(swaps_apply n hn _).1,if_pos i.property]
        · funext i
          change x (swaps n (.inl i.val)) = x (.inl i.val)
          rw [(swaps_apply n hn _).1,if_neg i.property]
      have r : cut n ((x ∘ swaps n) ∘ Sum.inr) = ((cut n a).1,(cut n b).2) := by
        apply Prod.ext
        · funext i
          change x (swaps n (.inr i.val)) = x (.inl i.val)
          rw [(swaps_apply n hn _).2,if_pos i.property]
        · funext i
          change x (swaps n (.inr i.val)) = x (.inr i.val)
          rw [(swaps_apply n hn _).2,if_neg i.property]
      change _ = conj (amp ψ n (cut n a).1 (cut n a).2 * amp ψ n (cut n b).1 (cut n b).2) *
        (amp ψ n (cut n b).1 (cut n a).2 * amp ψ n (cut n a).1 (cut n b).2)
      rw [flattening,flattening]
      unfold amp
      rw [← l,← r,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      rfl
    _ = ∑ z, f z := e.sum_comp f
    _ = _ := by
      simp only [f,Fintype.sum_prod_type,map_mul,Matrix.trace,Matrix.diag_apply,
        Matrix.mul_apply,gamma,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

theorem overlap_zero (h : normalized ψ) : overlap ψ (swaps 0) = 1 := by
  have hn : ∑ x, conj (ψ x)*ψ x = 1 := by
    simp only [← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_sum,
      Complex.normSq_eq_norm_sq,show ∑ x, ‖ψ x‖ ^ 2 = 1 from h,Complex.ofReal_one]
  have z : swaps 0 = 1 := by simp [swaps]
  rw [overlap,z,← (Equiv.sumArrowEquivProdArrow I I Orb).symm.sum_comp,Fintype.sum_prod_type]
  calc
    _ = (∑ x, conj (ψ x)*ψ x) * (∑ x, conj (ψ x)*ψ x) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      change conj (ψ a * ψ b) * (ψ a * ψ b) = _
      rw [map_mul]; ring
    _ = 1 := by rw [hn,one_mul]

theorem swap_all (ψ : State) (x : Eight) : copies ψ (x ∘ swaps 4) = copies ψ x := by
  have a : (x ∘ swaps 4) ∘ Sum.inl = x ∘ Sum.inr := by
    funext i
    change x (swaps 4 (.inl i)) = x (.inr i)
    rw [(swaps_apply 4 le_rfl _).1,if_pos i.isLt]
  have b : (x ∘ swaps 4) ∘ Sum.inr = x ∘ Sum.inl := by
    funext i
    change x (swaps 4 (.inr i)) = x (.inl i)
    rw [(swaps_apply 4 le_rfl _).2,if_pos i.isLt]
  unfold copies
  rw [a,b,mul_comm]

theorem overlap_four (h : normalized ψ) : overlap ψ (swaps 4) = 1 := by
  rw [← overlap_zero h]
  have e : swaps 0 = 1 := by simp [swaps]
  simp [overlap,swap_all,e]

theorem overlap_three (h : Alternating ψ) :
    overlap ψ (swaps 3) = overlap ψ (swaps 1) := by
  let a : Perm I := Equiv.swap 0 3
  let b := a.sumCongr a
  have e : b * swaps 3 = swaps 1 * b * swaps 4 := by
    ext x
    cases x with
    | inl i | inr i => fin_cases i <;> unfold b a <;> decide
  have z (x : Eight) : copies ψ (x ∘ b) = copies ψ x := by
    have ep : eps b = eps a * eps a := by simp only [Units.val_mul,Int.cast_mul,eps,b,Perm.sign_sumCongr]
    rw [copies_alt h,ep,eps_sq,one_mul]
  unfold overlap
  rw [← sum_reindex b (fun x => conj (copies ψ x) * copies ψ (x ∘ swaps 3))]
  apply sum_congr rfl
  intro x _
  rw [z,Function.comp_assoc,← Perm.coe_mul,e,Perm.coe_mul,← Function.comp_assoc,swap_all,
    Perm.coe_mul,← Function.comp_assoc,z]

theorem exterior_purity (alt : Alternating ψ) (unit : normalized ψ) :
    wedgeSq ψ = 2 - 32*p₁ ψ + 36*p₂ ψ := by
  have eq := norm_reduced alt
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one,
      overlap_zero unit,overlap_four unit,overlap_three alt,swap_trace ψ 1 (by decide),
      swap_trace ψ 2 (by decide)] at eq
  have h := congrArg Complex.re eq
  norm_num [Nat.choose,Complex.add_re,Complex.mul_re] at h
  unfold p₁ p₂ purity
  linarith

theorem score (alt : Alternating ψ) (unit : normalized ψ) (p : p₁ ψ = 7/54) :
    972 * p₂ ψ = 58 + 27 * wedgeSq ψ := by
  linarith only [exterior_purity alt unit, p]

end Purity16
