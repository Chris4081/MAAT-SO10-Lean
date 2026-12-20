import Purity.PairCost
noncomputable section
namespace MAAT.Fock.Rigidity
set_option maxHeartbeats 2600000
variable {w : Coeff} {x : Space}

lemma eat_make (X : Four) (w : Coeff) (v : Space) :
    eat X (make w v) = make w (eat X v) := by
  have hh (i : Axis) (z : Space) : eatLin X (take i z) = take i (eatLin X z) := eat_take X i z
  change eatLin X (make w v) = make w (eatLin X v)
  simp only [make,rowTake,map_smul,map_sum,hh]

lemma level4 (X : Four) : holes.level 4 (eat X full) := by
  change ∑ j, take j (put j (eat X full)) = (↑(4:ℕ):ℝ) • eat X full
  simp only [dual4_down,← take3_full]
  simp only [take3,eat,map_smul,map_sum,← Finset.smul_sum]
  norm_num
  module

lemma norm_rows (hw : skew w) (nw : norm2 w = 9/5)
    (hx : holes.level 2 x) (ex : en x = 72/25) (em : en (make w x) = (72/25)^2) :
    (∀ i j, ∑ k, w i k * w j k = if i=j then (9:ℝ)/25 else 0) ∧
    ∃ r : ℝ, r^2=8/5 ∧ x = r • make w full := by
  have ek : en (kill w x) = 648/125 := by
    have a := two_cost hw hx
    have b := two_kill hw hx
    rw [nw,ex] at a b
    linarith only [a,b,em]
  let z := br (make w full) x
  have zz : z^2=648/125 := by
    rwa [top_scalar w hx,en_smul,full_norm,mul_one] at ek
  have nz : z ≠ 0 := by intro e; rw [e] at zz; norm_num at zz
  have align : x = (z*5/9) • make w full := by
    apply norm_align
    · rw [ex,full_make hw,nw]; linarith only [zz]
    · rw [br_flip,full_make hw,nw]; unfold z; ring
  refine ⟨?_,z*5/9,by linarith only [zz],align⟩
  have zero : ∑ i, en (take i (kill w x) - (-5:ℝ) • rowPut w i x) = 0 := by
    rw [row_error (n:=0) w hx (-5),ek]
    have b := commutator hw x
    rw [em,ek,nw,ex] at b
    norm_num
    linarith only [b]
  intro i j
  have e := sub_eq_zero.mp (vanishes ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => en_pos (take i (kill w x) - (-5:ℝ) • rowPut w i x))).mp zero i
    (Finset.mem_univ _)))
  have f : ∀ k, put j (put k (make w full)) = w k j • full := by
    intro k
    rw [put_make hw,put_full,show make w 0 = 0 from (makeLin w).map_zero,zero_add,
      row_rel,put_full]
    simp [rowTake]
  rw [top_scalar w hx] at e
  change take i (z • full) = _ at e
  conv_rhs at e => rw [align]
  have u := congrArg (put j) e
  simp only [rowPut,map_sum,map_smul,car,put_full,map_zero,sub_zero,f] at u
  have v := congrArg (fun t => br t full) u
  have ff : br full full = 1 := full_norm
  simp only [br_smul,br_sum,ff,mul_one,← mul_assoc] at v
  have g : (∑ k, w i k * (z*5/9) * w k j) = -(z*5/9)*(∑ k, w i k*w j k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hw k j]; ring
  rw [g] at v
  apply mul_left_cancel₀ nz
  by_cases a : i=j
  · rw [if_pos a]
    rw [if_pos a.symm,ff] at v
    linarith only [v]
  · rw [if_neg a]
    rw [if_neg (Ne.symm a),br_zero] at v
    linarith only [v]

end MAAT.Fock.Rigidity
