import MAATSO10.TailPieces

/-! Sharp constants for disjoint tail patterns, including the 4-by-2
product in seven dimensions. All norms in the inequalities are squared. -/
noncomputable section
namespace MAAT.Fock.Tail
open MAAT.Cone MAAT.Heavy
set_option maxHeartbeats 2600000

def Pure (X : Four) (i : Axis) (b : Bool) : Prop :=
  ∀ s : Blade, decide (i ∈ s.val) ≠ b → X s = 0

lemma Pure.part_eq {X : Four} {i : Axis} {b : Bool} (h : Pure X i b) :
    part X i b = X := by
  funext s
  rw [part_at]
  split <;> first | rfl | exact (h s (by assumption)).symm

lemma Pure.other {X : Four} {i : Axis} {b : Bool} (h : Pure X i b) :
    part X i (!b) = 0 := by
  funext s
  rw [part_at]
  split
  · apply h
    cases b <;> simp_all
  · rfl

lemma Pure.amp {X : Four} {i : Axis} {b : Bool} (h : Pure X i b)
    (s : Face) (hs : decide (i ∈ s) ≠ b) : amp0 X s = 0 := by
  have e := amp_part X i b s
  rw [h.part_eq,if_neg hs] at e
  exact e

lemma Pure.no {X : Four} {i : Axis} (h : Pure X i false) (s : Face) (hs : i ∈ s) :
    amp0 X s = 0 := h.amp _ (by simp [hs])

lemma Pure.yes {X : Four} {i : Axis} (h : Pure X i true) (s : Face) (hs : i ∉ s) :
    amp0 X s = 0 := h.amp _ (by simp [hs])

lemma mix_zero (X : Four) : mix X 0 = 0 := by
  have h := mix_times 0 0 X
  simp only [zero_smul] at h
  exact (mix_comm X 0).trans h

lemma cross_slice {X Y : Four} {i : Axis} (hx : Pure X i false) (hy : Pure Y i true) :
    en (mix X Y) = en (portion (X+Y) i) ∧
    T (X+Y) i i = N Y ∧ N (X+Y)-T (X+Y) i i = N X := by
  have hf : part (X+Y) i false = X := by
    funext s
    by_cases h : i ∈ s.val
    · simp [part_at,h,hx s (by simp [h])]
    · simp [part_at,h,hy s (by simp [h])]
  have ht : part (X+Y) i true = Y := by
    have q := part_sum (X+Y) i
    rw [hf] at q; exact add_left_cancel q
  have he : mix X Y = portion (X+Y) i := by
    funext s
    rw [portion,← oct0_down,put_take_at]
    by_cases h : i ∈ s
    · rw [if_pos h,oct_hit _ h,hf,ht]
    · have a := mix_miss X Y h
      rw [show part Y i false = 0 from hy.other,mix_zero] at a
      rw [if_neg h,a]; rfl
  have h1 : T (X+Y) i i = N Y := by
    rw [one_mass,← amp_norm,amp_plus]
    simp only [en,br]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : i ∈ s
    · simp [mask,h,hx.no s h]
    · simp [mask,h,hy.yes s h]
  refine ⟨by rw [he],h1,?_⟩
  rw [h1,sub_eq_iff_eq_add,← amp_norm,← amp_norm,← amp_norm,amp_plus]
  simp only [en,br,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s
  · simp [hx.no s h]
  · simp [hy.yes s h]

/-- In particular, adding two different tail indices to a two-form on
the complementary seven-space converts the desired estimate to this one. -/
theorem missing_product {X Y : Four} {i j : Axis} (hij : i ≠ j)
    (hx : Pure X i false) (hy : Pure Y i true)
    (ha : Pure X j false) (hb : Pure Y j false) :
    en (mix X Y) ≤ 4*N X*N Y := by
  have h0 : part (X+Y) j false = X+Y := by
    apply Pure.part_eq; intro s h
    simp [ha s h,hb s h]
  have h1 : absent (oct0 (X+Y)) j = oct0 (X+Y) := by
    funext s
    rw [absent,take_put_at]
    split
    · next h =>
        have e := oct_dilate (X+Y) j 0 s
        rw [show dilate (X+Y) j 0 = X+Y from h0,if_pos h,zero_mul] at e
        exact e.symm
    · rfl
  obtain ⟨m,t,r⟩ := cross_slice hx hy
  have h := submass (X+Y) i j
  rw [if_neg hij,sub_zero,h1,oct0_down,← portion_norm,← m,r,t] at h
  linarith only [h]

lemma vanish {x : Space} (h : en x = 0) : x = 0 := by
  funext s
  have k := Finset.single_le_sum (f:=fun a => x a*x a)
    (fun a _ => mul_self_nonneg _) (Finset.mem_univ s)
  change x s*x s ≤ en x at k
  change x s = 0
  nlinarith only [k,h]

lemma complete {x : Space} {i : Axis} (h : en (put i x) = en x) :
    take i (put i x) = x := by
  have e : take i x = 0 := vanish (by linarith only [h,pyth i x])
  rw [car',if_pos rfl,e,map_zero,sub_zero]

lemma simple_take {X : Four} {i j k : Axis}
    (ht : en (amp3 X i j k) = T X i i) {y : Space} (hy : direct.level 8 y) :
    en (take3 X i y) ≤ en y * T X i i := by
  have he : en (tri2 X i j k) = T X i i := by
    have a := tri2_mass X i j k
    have b := amp3_mass X i j k
    simp only [tri3,en,br_full] at a
    simp only [amp4,en,br_empty] at b
    unfold en at ht ⊢
    linarith only [a,b,ht]
  have a := pyth j (tri0 X i)
  have b := pyth k (tri1 X i j)
  rw [tri0_down,tri_norm] at a
  rw [tri1_down,he] at b
  have e1 : take j (put j (tri0 X i)) = tri0 X i := by
    apply complete; rw [tri0_down,tri_norm]
    linarith only [a,b,en_pos (take j (tri0 X i)),en_pos (take k (tri1 X i j))]
  have e2 : take k (put k (tri1 X i j)) = tri1 X i j := by
    apply complete; rw [tri1_down,he]
    linarith only [a,b,en_pos (take j (tri0 X i)),en_pos (take k (tri1 X i j))]
  rw [tri0_down] at e1
  rw [tri1_down] at e2
  obtain ⟨v,hv,hn⟩ := one_hole (tri2_level X i j k)
  obtain ⟨w,_,hw,_⟩ := two_holes hy
  have move : make w (rowTake v 0 full) = rowTake v 0 y := by
    change makeLin w _ = _
    rw [← hw]
    simp only [rowTake,map_sum,map_smul]
    simp only [show ∀ x, makeLin w x = make w x from fun x => rfl,take_make]
  have ee : take3 X i y = take j (take k (rowTake v 0 y)) := by
    rw [← move,← hw,take3_make,take3_full,← e1,← e2,← hv,take_make,take_make]
  rw [ee]
  have p := row_pyth v 0 y
  rw [hn,he] at p
  linarith only [p,en_pos (rowPut v 0 y),pyth k (rowTake v 0 y),
    en_pos (put k (rowTake v 0 y)),pyth j (take k (rowTake v 0 y)),
    en_pos (put j (take k (rowTake v 0 y)))]

lemma scalar_cancel {x a b u v : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : x = 2*u) (hl : u^2 ≤ v*a) (hm : v ≤ x*b) : x ≤ 4*a*b := by
  rcases hx.eq_or_lt with q|q
  · rw [← q]; positivity
  apply le_of_mul_le_mul_left _ q
  linarith only [congrArg (fun z : ℝ => z^2) he,hl,mul_le_mul_of_nonneg_right hm ha]

theorem triple_product {X Y : Four} {i j k : Axis} (h : i ≠ j) (l : i ≠ k) (m : j ≠ k)
    (hx : Pure X i false) (hy : Pure Y i true)
    (hj : Pure Y j true) (hk : Pure Y k true) :
    en (mix X Y) ≤ 4*N X*N Y := by
  obtain ⟨e,t,r⟩ := cross_slice hx hy
  have ht : en (amp3 (X+Y) i j k) = T (X+Y) i i := by
    rw [three_mass _ h l m,one_mass,amp_plus]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases a : i ∈ s
    · by_cases b : j ∈ s
      · by_cases c : k ∈ s
        · simp [mask,a,b,c]
        · simp [mask,a,c,hx.no s a,hk.yes s c]
      · simp [mask,a,b,hx.no s a,hj.yes s b]
    · simp [mask,a]
  let Z := X+Y
  let y := portion Z i
  have h0 := br_cs (take3 Z i y) (put i (amp0 Z))
  have p := portion_exact Z i
  change en y = 2*br (take3 Z i y) (put i (amp0 Z)) at p
  have b := simple_take ht (portion_level Z i)
  rw [t] at b
  rw [amp_rest,r] at h0
  rw [e]
  change en y ≤ _
  exact scalar_cancel (en_pos y) (nn X) (nn Y) p h0 b

end MAAT.Fock.Tail
