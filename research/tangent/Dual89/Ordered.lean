import Dual89.Witness
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91 PairBox PairLift

lemma threeValues (f : Orb → ℝ) (o : Antitone f) (tr : ∑ i, f i = 4)
    (s : ∑ i, f i^2 = 56/27)
    (v : ∀ i, f i = 70/93 ∨ f i = 52/93 ∨ f i = 64/279) :
    f 0 = 70/93 ∧ f 1 = 70/93 ∧ f 2 = 52/93 ∧ f 3 = 52/93 := by
  let g (i : Orb) := (f i-52/93)*(f i-64/279)
  let k (i : Orb) := (f i-70/93)*(f i-52/93)
  have gs : ∑ i, g i = 2*((70/93-52/93)*(70/93-64/279)) := by
    unfold g
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at tr s ⊢
    linarith only [tr,s]
  have ks : ∑ i, k i = 6*((64/279-70/93)*(64/279-52/93)) := by
    unfold k
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at tr s ⊢
    linarith only [tr,s]
  have gp (i : Orb) : 0 ≤ g i := by
    unfold g;rcases v i with a|a|a <;> rw [a] <;> norm_num
  have kp (i : Orb) : 0 ≤ k i := by
    unfold k;rcases v i with a|a|a <;> rw [a] <;> norm_num
  have upper (i : Orb) : f i ≤ 70/93 := by rcases v i with a|a|a <;> linarith only [a]
  have lower (i : Orb) : 64/279 ≤ f i := by rcases v i with a|a|a <;> linarith only [a]
  have first : f 1 = 70/93 := by
    by_contra bad
    have low : f 1 ≤ 52/93 := by rcases v 1 with a|a|a <;> first | contradiction | linarith only [a]
    have z (i : Orb) (hi : 1 ≤ i) : g i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((o hi).trans low)) (sub_nonneg.mpr (lower i))
    have top : g 0 ≤ (70/93-52/93)*(70/93-64/279) := by
      unfold g;rcases v 0 with a|a|a <;> rw [a] <;> norm_num
    simp [Fin.sum_univ_succ] at gs
    linarith only [gs,top,z 1 le_rfl,z 2 (by decide),z 3 (by decide),z 4 (by decide),
      z 5 (by decide),z 6 (by decide),z 7 (by decide),z 8 (by decide),z 9 (by decide)]
  have first0 := le_antisymm (upper 0) (first ▸ o (show (0:Orb) ≤ 1 by decide))
  have second : f 2 ≤ 52/93 := by
    rcases v 2 with a|a|a
    · simp [Fin.sum_univ_succ] at gs
      unfold g at gs
      rw [a,first,first0] at gs
      have tail := And.intro (gp 3) (And.intro (gp 4) (And.intro (gp 5)
        (And.intro (gp 6) (And.intro (gp 7) (And.intro (gp 8) (gp 9))))))
      unfold g at tail
      linarith only [gs,tail]
    all_goals linarith only [a]
  have third : 52/93 ≤ f 3 := by
    rcases v 3 with a|a|a
    · linarith only [a]
    · linarith only [a]
    have z (i : Orb) (hi : 3 ≤ i) :
        k i = (64/279-70/93)*(64/279-52/93) := by
      unfold k
      rw [le_antisymm ((o hi).trans_eq a) (lower i)]
    simp [Fin.sum_univ_succ] at ks
    linarith only [ks,kp 0,kp 1,kp 2,z 3 le_rfl,z 4 (by decide),z 5 (by decide),
      z 6 (by decide),z 7 (by decide),z 8 (by decide),z 9 (by decide)]
  have c := o (show (2:Orb) ≤ 3 by decide)
  exact ⟨first0,first,le_antisymm second (third.trans c),le_antisymm (c.trans second) third⟩

end Dual89
#print axioms Dual89.threeValues
