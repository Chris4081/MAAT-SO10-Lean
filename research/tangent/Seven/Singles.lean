import Seven.Endpoint

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairLift (blade block)
set_option maxRecDepth 11500
theorem not_flat (b : ℝ) (hb : b^2 = 1/18) (A : Finset Orb) :
    occSum (phState (-3) b) A ≠ 56/27 := by
  let f (i : Orb) := if block i < 2 then 6 else 2
  have e : (↑(∑ i ∈ A, f i) : ℝ) = 9*occSum (phState (-3) b) A := by
    rw [Nat.cast_sum,occSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (↑(f i) : ℝ) = 9*t (phState (-3) b) i
    rw [phT (-3) b (by norm_num) hb]
    unfold f
    split <;> norm_num
  intro eq
  rw [eq] at e
  have t : 3*(∑ i ∈ A, f i) = 56 := by
    have e' : 3*(↑(∑ i ∈ A, f i) : ℝ) = 56 := by linarith only [e]
    exact_mod_cast e'
  omega

theorem single_fit (b : ℝ) (hb : b^2 = 1/18) (j : Fin 210)
    (hj : ∃ i, blade i = (numbering j).val)
    (r : (bladeContraction (phState (-3) b) j).im = 0) :
    ∃ m : ℝ, mismatch (phState (-3) b) m j = 0 := by
  obtain ⟨i,hi⟩ := hj
  have hz : b ≠ 0 := by intro e;rw [e] at hb;norm_num at hb
  let x := phState (-3) b
  have e : x j = phVec (-3) b i := by
    change phSpace (-3) b (numbering j).val = _
    rw [←hi,phAt]
  have attr : (x j).im = 0 ∧ (x j).re ≠ 0 := by
    rw [e]
    fin_cases i <;> simp [phVec,hz]
  let d := occSum x (numbering j).val - 56/27
  have nd : d ≠ 0 := sub_ne_zero.mpr (not_flat _ hb _)
  let c := bladeContraction x j
  have rc : c.im = 0 := r
  let m := (W x - c.re/(x j).re)/d
  have a : alpha x m (numbering j).val = c.re/(x j).re := by
    change W x - (W x - c.re/(x j).re)/d*d = _
    rw [div_mul_cancel₀ _ nd]; ring
  refine ⟨m,sub_eq_zero.mpr ?_⟩
  change c = (alpha x m (numbering j).val : ℂ)*conj (x j)
  rw [a]
  apply Complex.ext <;> simp [attr.1,rc,div_mul_cancel₀ _ attr.2]

theorem single_row (A : Finset Orb) (a : A ∈ triples) (j l : Fin 210)
    (h : j ∈ row A) (g : l ∈ row A) (u : ∃ i, blade i = (numbering j).val)
    (v : ∃ i, blade i = (numbering l).val) : j = l := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨k,hk⟩ := v
  have general : ∀ i k, i ≠ k → (blade i ∩ blade k).card ≤ 2 := by decide +kernel
  have eq : i = k := by
    by_contra ne
    have d : A ⊆ blade i ∩ blade k := by
      rw [hi,hk]
      exact Finset.subset_inter (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2
    have e := (Finset.card_le_card d).trans (general i k ne)
    rw [(in_triples A).mp a] at e
    norm_num at e
  exact numbering.injective (Subtype.ext (by rw [←hi,←hk,eq]))

end Seven
#check Seven.not_flat
#print axioms Seven.not_flat
#check Seven.single_fit
#print axioms Seven.single_fit
#check Seven.single_row
#print axioms Seven.single_row
