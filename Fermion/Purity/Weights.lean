import Purity.Row
noncomputable section
namespace MAAT.Fock.Rigidity
set_option maxHeartbeats 2300000
variable {w : Coeff} {i : Axis} {x : Space}

lemma weight_identity (hw : skew w) (hx : holes.level 3 x) (hi : put i x = 0)
    (hs : en (make w x) = 3/2 * norm2 w * en x)
    (hu : 0 < norm2 w) (ht : 0 < en x)
    (j : Axis) (hj : j ≠ i) :
    let r := ∑ k, (w j k)^2
    norm2 w * en (put j x) = norm2 w * en x - 3 * r * en x ∧ 4*r ≤ norm2 w := by
  obtain ⟨eq,cost,recover,zero⟩ := saturated hw hx hi hs
  let y := kill w x
  have py : holes.level 1 y := kill_level w hx
  have other : br (make w (put j y)) (rowTake w j y) = 0 := by
    rw [br_flip,row_adj]
    unfold rowPut
    rw [br_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [br_smul,put_make hw,br_add,row_adj,show rowPut w k y = 0 from zero k,br_zero]
    have top : put k (put j y) = 0 := by
      have hh : holes.level 0 (put j y) := holes.lower py j
      rw [level_top hh,map_smul,put_full,smul_zero]
    rw [top,show make w 0 = 0 from (makeLin w).map_zero,br_zero]
    ring
  have termval : term w x j = (∑ k, (w j k)^2)*en x := by
    have hh := row_pyth w j y
    rw [show rowPut w j y = 0 from zero j,show en 0 = 0 from br_zero _,add_zero,
      show en y = norm2 w*en x from eq] at hh
    apply mul_left_cancel₀ hu.ne'
    calc
      _ = br (norm2 w • put j x) (rowTake w j y) := by
        rw [br_smul,br_flip,row_adj,term]
      _ = en (rowTake w j y) := by
        rw [← map_smul,← recover,put_make hw,br_add,other,zero_add]; rfl
      _ = _ := by rw [hh]; ring
  have hkill : kill w (put j x) = put j y := by
    have hk (a b : Axis) : put b (put a (put j x)) = put j (put b (put a x)) := by
      rw [put_put a j,map_neg,put_put b j,neg_neg]
    simp only [y,kill,rowPut,map_smul,map_sum,hk]
  have dp : norm2 w * en (put j x) = en (put j y) + term w x j := by
    calc
      _ = br (put j (make w y)) (put j x) := by
        rw [show make w y = norm2 w • x from recover,map_smul,br_smul]; rfl
      _ = _ := by
        rw [put_make hw,br_add,dual_pair,hkill,row_adj]; rfl
  have cy : 4*term w x j = en (take j y) := cost_eq hx hi cost j hj
  have sum := pyth j y
  rw [show en y = norm2 w * en x from eq] at sum
  dsimp only
  constructor
  · linarith only [dp,cy,sum,termval]
  · apply le_of_mul_le_mul_right _ ht
    linarith only [cy,sum,termval,en_pos (put j y)]

lemma local_weights (X : Four) (i j : Axis) (hj : j ≠ i)
    (hp : 0 < T X i i) (hq : 0 < N X - T X i i)
    (hs : en (portion X i) = 6*T X i i*(N X-T X i i)) :
    let r := en (put j (portion X i))
    let u := en (portion X i)
    u * en (put j (tri0 X i)) = u * T X i i - 3 * r * T X i i ∧ 4*r ≤ u := by
  let z := portion X i
  have hh : holes.level 2 z := duality (portion_level X i) (m:=2) rfl
  have hn := dual_norm hh
  have hr : ∑ k, (dual2 z j k)^2 = en (put j z) := by
    have h : (∑ k, en (put k (put j z))) = (↑(1:ℕ):ℝ)*en (put j z) :=
      holes.energy (holes.lower hh j)
    simp only [dual_top hh,en,br_full,Nat.cast_one,one_mul] at h
    simpa only [pow_two] using h
  have ha : 0 < norm2 (dual2 z) := by rw [hn,show en z = _ from hs]; positivity
  have ht := tri_norm X i
  have he : en (make (dual2 z) (tri0 X i)) =
      3/2 * norm2 (dual2 z) * en (tri0 X i) := by
    rw [← take3_full X i,← take3_make,dual_inverse hh,hn,take3_full,ht]
    have c := br_cs (take3 X i z) (put i (amp0 X))
    have l := portion_exact X i
    unfold localTerm at l
    rw [amp_rest] at c
    have up := take3_sharp X i (portion_level X i)
    apply le_antisymm up
    apply le_of_mul_le_mul_right _ hq
    have hf : br (take3 X i z) (put i (amp0 X)) = 3*T X i i*(N X-T X i i) := by
      dsimp [z]
      linarith only [hs,l]
    rw [hf] at c
    rw [show en z = _ from hs]
    linarith only [c]
  have hit := weight_identity (dual_skew z) (tri0_level X i) (tri_fixed X i)
    he ha (ht.symm ▸ hp) j hj
  dsimp only at hit ⊢
  rw [hr,hn,ht] at hit
  exact hit

end MAAT.Fock.Rigidity
