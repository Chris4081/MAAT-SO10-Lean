import Upper96.Challenge
import CoupledAB
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def cross (v : Coeff) := ∀ i j, (i.val < 6 ↔ j.val < 6) → v i j=0

lemma band_dual (X : Four) :
    ∃ v, skew v ∧ cross v ∧ make v full=band X ∧ norm2 v=Z X := by
  have q : direct.level 8 (band X) := by
    change ∑ i, put i (take i (band X)) = _
    funext s
    have a : ∑ i, put i (take i (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
    have b := congrFun a s
    simp only [Finset.sum_apply,put_take_at,Pi.smul_apply,smul_eq_mul] at b ⊢
    by_cases h : deg s = 3
    · simpa only [band,h,if_true] using b
    · simp [band,h]
  have u := duality q (m:=2) rfl
  refine ⟨dual2 (band X),dual_skew _,?_,dual_inverse u,dual_norm u⟩
  intro i j h
  by_cases e : i=j
  · subst j
    linarith only [dual_skew (band X) i i]
  have aux : ∀ i j : Axis, (i.val < 6 ↔ j.val < 6) → i ≠ j →
      deg ((Finset.univ.erase j).erase i) ≠ 3 := by decide +kernel
  simp only [dual2,put_at,band]
  split_ifs <;> first | rfl | simp_all only [aux i j h e,mul_zero]

lemma sum_cs (x y : Axis → Space) :
    (∑ i, br (x i) (y i))^2 ≤ (∑ i, en (x i))*(∑ i, en (y i)) := by
  simpa only [Fintype.sum_prod_type,br,en,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Axis × Face => x p.1 p.2)
      (fun p => y p.1 p.2)

lemma halves {v : Coeff} (_hv : skew v) (cv : cross v) (f : Axis → Axis → ℝ)
    (sym : ∀ i j, f i j=f j i) (z : ∀ i j, v i j=0 → f i j=0) :
    (∑ i, ∑ j, f i j) = 2*(∑ i, if i.val<6 then ∑ j, f i j else 0) := by
  have q (i j : Axis) : f i j=(if i.val<6 then f i j else 0)+(if j.val<6 then f j i else 0) := by
    rw [sym j i]
    split_ifs with a b <;> simp
    all_goals rw [z i j (cv _ _ (by tauto))]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [q i j]
  simp only [Finset.sum_add_distrib,← Finset.ite_sum_zero]
  rw [Finset.sum_comm (f:=fun i j => if j.val<6 then f j i else 0)]
  simp only [← Finset.ite_sum_zero,two_mul]

lemma outer_norm {v : Coeff} (hv : skew v) (cv : cross v) :
    (∑ i, if i.val<6 then ∑ j, (v i j)^2 else 0)=norm2 v := by
  unfold norm2
  rw [halves hv cv (fun i j => (v i j)^2) (by intro i j;dsimp only;rw [hv i j,neg_sq])
    (by intro i j h;dsimp only;rw [h];norm_num)]
  ring

lemma outer_pair {v : Coeff} (hv : skew v) (cv : cross v) (x y : Space) :
    br (make v x) y = ∑ i, if i.val<6 then br (rowTake v i x) (put i y) else 0 := by
  have s (i j : Axis) : v i j * br (take j x) (put i y) = v j i * br (take i x) (put j y) := by
    rw [hv j i,adj,adj,put_put j i,br_neg,neg_mul,mul_neg]
  simp only [make,br_smul,br_sum,adj,br_flip (put _ _) (rowTake _ _ _)]
  simp only [rowTake,br_sum,br_smul]
  rw [halves hv cv (fun i j => v i j * br (take j x) (put i y)) s
    (by intro i j h;dsimp only;rw [h,zero_mul])]
  ring

end MAAT.Fock.Cap.AB
