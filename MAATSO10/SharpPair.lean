import MAATSO10.CayleyFamily
/-! Pair creation on a three-hole state with one fixed occupied axis.
In the row estimate eight units of energy remain after removing that axis. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 850000

lemma kill_level (w : Coeff) {x : Space} (hx : holes.level 3 x) :
    holes.level 1 (kill w x) := by
  have he (i j : Axis) : ∑ k, take k (put k (put j (put i x))) =
      (↑(1:ℕ):ℝ) • (put j (put i x)) := holes.lower (holes.lower hx i) j
  change ∑ k, take k (put k (kill w x)) = _
  unfold kill rowPut
  simp only [map_smul,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.smul_sum,he,Nat.cast_one,one_smul]

lemma kill_fixed (w : Coeff) {i : Axis} {x : Space} (hi : put i x = 0) :
    put i (kill w x) = 0 := by
  have h (a b : Axis) : put i (put b (put a x)) = 0 := by
    rw [put_put i b,put_put i a,hi,map_zero,map_neg,map_zero,neg_zero,neg_zero]
  simp only [kill,rowPut,map_smul,map_sum,h,smul_zero,Finset.sum_const_zero]

lemma row_cost (w : Coeff) {i : Axis} {x : Space} (hx : holes.level 3 x)
    (hi : put i x = 0) : en (kill w x) ≤ 2*∑ j, en (rowPut w j x) := by
  let y := kill w x
  have mass : (∑ j, en (put j y)) = 1*en y := by
    simpa only [holes,Nat.cast_one] using holes.energy (kill_level w hx)
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => pyth j y
  rw [Finset.sum_add_distrib,mass,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at total
  have fixed : en (take i y) = en y := by
    have e := pyth i y
    rw [show put i y = 0 from kill_fixed w hi,show en 0 = 0 from br_zero _,zero_add] at e
    exact e
  have row (j : Axis) : 8*br (rowPut w j (put j x)) y ≤
      16*en (rowPut w j x)+en (take j y)-(if j=i then en y else 0) := by
    by_cases h : j=i
    · subst j
      simp only [hi,rowPut,map_zero,smul_zero,Finset.sum_const_zero,br_zero,fixed,if_true]
      have hp := en_pos (rowPut w i x)
      unfold rowPut at hp
      linarith
    have he : rowPut w j (put j x) = -put j (rowPut w j x) := by
      simp only [rowPut,map_sum,map_smul,put_put j _ x,smul_neg,Finset.sum_neg_distrib,neg_neg]
    rw [if_neg h,he,br_neg,coadj]
    have hs := en_pos ((4:ℝ) • rowPut w j x + take j y)
    unfold en at hs ⊢
    rw [br_add,br_smul,br_flip (rowPut w j x) (_+_),br_add,br_smul,br_flip (take j y) (_+_),br_add,br_smul,
      br_flip (rowPut w j x) (take j y)] at hs
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun j _ => row j
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ i),← br_sum] at hsum
  have he : br (∑ j, rowPut w j (put j x)) y = 2*en y := by
    change _ = 2*br (kill w x) y
    rw [kill,br_smul]; ring
  rw [he] at hsum
  change en y ≤ _
  norm_num at total
  linarith only [hsum,total]

theorem make_sharp {w : Coeff} (hw : skew w) {i : Axis} {x : Space}
    (hx : holes.level 3 x) (hi : put i x = 0) :
    en (make w x) ≤ 3/2 * norm2 w * en x := by
  have h : en (kill w x) ≤ norm2 w * en x := by
    rcases (en_pos (kill w x)).eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg (by unfold norm2; positivity) (en_pos _)
    apply le_of_mul_le_mul_left _ h
    have hcs := br_cs (make w (kill w x)) x
    rw [dual_pair] at hcs
    calc
      _ = br (kill w x) (kill w x)^2 := (pow_two _).symm
      _ ≤ _ := hcs
      _ ≤ norm2 w * en (kill w x) * en x :=
        mul_le_mul_of_nonneg_right (make_bound0 hw (kill_twice w hx)) (en_pos _)
      _ = _ := by ring
  linarith only [h,row_cost w hx hi,commutator hw x]

end MAAT.Fock
