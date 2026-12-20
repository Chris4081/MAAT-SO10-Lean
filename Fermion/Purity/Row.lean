import MAATSO10.Dilate
/-! Necessary equality conditions in the sharp three-hole estimate.
Uses only the existing real CAR model, without a postulated normal form. -/
noncomputable section
namespace MAAT.Fock
namespace Rigidity
set_option maxHeartbeats 2600000
variable {w : Coeff} {i : Axis} {x : Space}

lemma vanishes {v : Space} (h : en v = 0) : v = 0 := by
  funext s
  have p := Finset.single_le_sum (f := fun t => v t * v t)
    (fun t _ => mul_self_nonneg _) (Finset.mem_univ s)
  change _ ≤ en v at p
  rw [h] at p
  change v s = 0
  nlinarith

lemma en_smul (a : ℝ) (v : Space) : en (a • v) = a^2 * en v := by
  unfold en
  rw [br_smul,br_flip,br_smul]
  ring

lemma eq_on_sum {f g : Axis → ℝ} (h : ∀ i, f i ≤ g i) (he : ∑ i, f i = ∑ i, g i)
    (j : Axis) : f j = g j := by
  by_contra hb
  exact he.not_lt (Finset.sum_lt_sum (fun i _ => h i)
    ⟨j,Finset.mem_univ _,lt_of_le_of_ne (h j) hb⟩)

def term (w : Coeff) (x : Space) (j : Axis) :=
  br (rowPut w j (put j x)) (kill w x)

lemma term_other (w : Coeff) (x : Space) (j : Axis) :
    term w x j = -br (rowPut w j x) (take j (kill w x)) := by
  have hm : rowPut w j (put j x) = -put j (rowPut w j x) := by
    simp only [rowPut,map_sum,map_smul,put_put j _ x,smul_neg,Finset.sum_neg_distrib,neg_neg]
  rw [term,hm,br_neg,coadj,br_flip]

lemma cost_eq (hx : holes.level 3 x) (hi : put i x = 0)
    (he : en (kill w x) = 2*∑ j, en (rowPut w j x)) (j : Axis) (hj : j ≠ i) :
    4 * term w x j = en (take j (kill w x)) := by
  let y := kill w x
  have mass : (∑ k, en (put k y)) = 1*en y := by
    simpa only [holes,Nat.cast_one] using holes.energy (kill_level w hx)
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl fun k _ => pyth k y
  rw [Finset.sum_add_distrib,mass,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at total
  norm_num at total
  have cs (k : Axis) : (term w x k)^2 ≤ en (rowPut w k x)*en (take k y) := by
    rw [term_other,neg_sq]
    exact br_cs _ _
  have row (k : Axis) : 8*term w x k ≤
      16*en (rowPut w k x)+en (take k y)-(if k=i then en y else 0) := by
    split
    · next hk =>
      subst k
      have hh := pyth i y
      rw [show put i y = 0 from kill_fixed w hi,show en 0 = 0 from br_zero _,zero_add] at hh
      have ht : term w x i = 0 := by simp [term,hi,rowPut]
      rw [ht,hh]
      linarith only [en_pos (rowPut w i x)]
    · have hq := cs k
      apply le_of_sq_le_sq _ (by linarith only [en_pos (rowPut w k x),en_pos (take k y)])
      nlinarith only [hq,sq_nonneg (16*en (rowPut w k x)-en (take k y))]
  have ts : ∑ k, term w x k = 2*en y := by
    unfold term
    rw [← br_sum]
    change _ = 2*br (kill w x) (kill w x)
    conv_rhs => rhs; lhs; unfold kill
    rw [br_smul]
    ring
  have eq := eq_on_sum row (by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,ts]
    change en y = _ at he
    linarith only [he,total]) j
  rw [if_neg hj,sub_zero] at eq
  have hq := cs j
  change 4*term w x j = en (take j y)
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  nlinarith only [hq,congrArg (fun z : ℝ => z*en (take j y)) eq,
    sq_nonneg (4*term w x j-en (take j y))]

lemma saturated (hw : skew w) (hx : holes.level 3 x) (hi : put i x = 0)
    (hs : en (make w x) = 3/2 * norm2 w * en x) :
    en (kill w x) = norm2 w * en x ∧
    en (kill w x) = 2*∑ j, en (rowPut w j x) ∧
    make w (kill w x) = norm2 w • x ∧
    ∀ j, rowPut w j (kill w x) = 0 := by
  let y := kill w x
  have lb : 0 ≤ norm2 w := by unfold norm2; positivity
  have b := make_bound0 hw (kill_twice w hx)
  have test := en_pos (make w y - norm2 w • x)
  have expand : en (make w y - norm2 w • x) =
      en (make w y) - 2*norm2 w*en y + (norm2 w)^2 * en x := by
    have z : br (make w y) x = en y := dual_pair w y x
    have q : br (make w y) (norm2 w • x) = norm2 w * en y := by
      rw [br_flip,br_smul,br_flip x,z]
    rw [en,br_sub,br_flip (make w y) (_-_),br_sub,br_flip (_ • _) (_-_),br_sub,
        q,br_smul,br_flip x (make w y),z,show br (norm2 w • x) (norm2 w • x) = _ from en_smul _ _,← en]
    ring
  have hcost := row_cost w hx hi
  have hc := commutator hw x
  have hh : en y = norm2 w * en x := by
    have cs := br_cs (make w y) x
    rw [dual_pair] at cs
    change en y ^ 2 ≤ en (make w y) * en x at cs
    change en (make w y) ≤ norm2 w * en y at b
    change en y ≤ _ at hcost
    change _ = en y + _ at hc
    have hh' : norm2 w * en x ≤ en y := by linarith only [hcost,hc,hs]
    nlinarith only [cs,hh',mul_le_mul_of_nonneg_right b (en_pos x),en_pos y,mul_nonneg lb (en_pos x)]
  have rel : make w y = norm2 w • x := by
    apply sub_eq_zero.mp
    apply vanishes
    rw [expand] at test ⊢
    change en (make w y) ≤ norm2 w * en y at b
    rw [hh] at b test ⊢
    linarith only [b,test]
  refine ⟨hh,by dsimp [y] at hh; linarith only [hc,hh,hs],rel,?_⟩
  have h := commutator hw y
  rw [rel,en_smul,show kill w y = 0 from kill_twice w hx,
    show en 0 = 0 from br_zero _,hh] at h
  intro j
  apply vanishes
  have single := Finset.single_le_sum (f := fun k => en (rowPut w k y))
    (fun _ _ => en_pos _) (Finset.mem_univ j)
  change en (rowPut w j y) = 0
  linarith only [single,h,en_pos (rowPut w j y)]

end Rigidity
end MAAT.Fock
