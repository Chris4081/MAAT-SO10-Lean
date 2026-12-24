import FermionGeometry.Blade16
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 4500000

def vol (i j : Orb) (x : Eight) :=
  pair (put i (word (x ∘ Sum.inl))) (put j (word (x ∘ Sum.inr)))

theorem vol_block (i j : Orb) (x : Eight) (a b : Perm I) :
    vol i j (x ∘ a.sumCongr b) = eps (a.sumCongr b) * vol i j x := by
  have ep : eps (a.sumCongr b) = eps a * eps b := by simp [eps,Perm.sign_sumCongr]
  change pair (put i (word ((x ∘ Sum.inl) ∘ a))) (put j (word ((x ∘ Sum.inr) ∘ b))) = _
  rw [word_alt,word_alt,ep,vol]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem crossing (i j x y : Orb) (A B : Space) :
    pair (put i (put x A)) (put j (put y B)) =
      -pair (put i (put y A)) (put j (put x B)) := by
  have e (a b : Orb) : pair (put i (put a A)) (put j (put b B)) =
      pair (put i A) (put j (put a (put b B))) := by
    rw [pc i a,map_neg,LinearMap.neg_apply,pair_put,pc a j,map_neg,neg_neg]
  rw [e,e,pc x y,map_neg,map_neg]

theorem vol_first (i j : Orb) (x : Eight) :
    vol i j (x ∘ trans 0) = -vol i j x := by
  let A := put (x (.inl 1)) (put (x (.inl 2)) (put (x (.inl 3)) vac))
  let B := put (x (.inr 1)) (put (x (.inr 2)) (put (x (.inr 3)) vac))
  exact crossing i j (x (.inr 0)) (x (.inl 0)) A B

theorem vol_trans (i j : Orb) (x : Eight) (k : I) :
    vol i j (x ∘ trans k) = -vol i j x := by
  let a := Equiv.swap (0:I) k
  let D := a.sumCongr a
  have ep : eps D = 1 := by
    have e : eps D = eps a * eps a := by
      simp only [D,eps,Perm.sign_sumCongr,Units.val_mul,Int.cast_mul]
    rw [e,eps_sq]
  have ba (t : Eight) : vol i j (t ∘ D) = vol i j t := by rw [vol_block,ep,one_mul]
  have eq : trans k * D = D * trans 0 := by
    ext z
    cases z with
    | inl l | inr l => fin_cases l <;> fin_cases k <;> unfold D a <;> decide
  rw [← ba (x ∘ trans k),Function.comp_assoc,← Perm.coe_mul,eq,Perm.coe_mul,
    ← Function.comp_assoc,vol_first,ba]

theorem vol_swaps (i j : Orb) (x : Eight) (n : ℕ) (hn : n ≤ 4) :
    vol i j (x ∘ swaps n) = eps (swaps n) * vol i j x := by
  have z : eps (swaps n) = (-1)^n := by simp [eps,swaps_sign n hn]
  rw [z]
  interval_cases n <;> norm_num [swaps,Perm.coe_mul,← Function.comp_assoc,vol_trans]

theorem vol_rep (i j : Orb) (x : Eight) {s : Finset Slots} (hs : s ∈ choices) :
    vol i j (x ∘ rep s) = eps (rep s) * vol i j x := by
  have h : s.toRight.card ≤ 4 := card_le_univ _
  rw [rep,dif_pos hs,eps_mul,Perm.coe_mul,← Function.comp_assoc,vol_swaps _ _ _ _ h,vol_block]
  ring

end Purity16
