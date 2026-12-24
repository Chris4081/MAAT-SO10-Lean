import Range91.Coupled

/-! A second application of the coupled two-axis cut after rescaling
the last orbital. The min of the two residual occupations is valid
for both rows. All cuts use a single reflected state. -/
noncomputable section
namespace Range91
open Fock16 Purity16 Finset CPair
set_option maxHeartbeats 6200000

def NestedTwo (W j t f : ℝ) : Prop :=
  ∃ x R : ℝ, R ≤ 4*x*(1-j-x) ∧ W-R ≤ 6*j*(1-j) ∧
    ∀ a : ℝ, 0 ≤ a → ∃ r u p : ℝ, 0 ≤ r ∧ r ≤ t ∧ 0 ≤ u ∧ u ≤ f ∧
       Two (1+a*j) ((1+a)*W-a*R) ((1+a)*r-a*x) ((1+a)*u-a*x) p

theorem nested_pair (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (diag : Diagonal x) :
    NestedTwo (wt (CPair.coeff x)) (occ x 9) (occ x 7) (occ x 5) := by
  obtain ⟨a,ha,a7,rem,z7,z5,z⟩ := nested_rows x hx unit diag o
  have a5 := compressed_axis ha.space (by decide : (5:Orb) ∈ bottom)
  let d := dil a 9 0
  let m := min (occ d 7) (occ d 5)
  have nn : 0 ≤ m := le_min (sq_nonneg _) (sq_nonneg _)
  have r7 := residual _ _ _ (by decide) z7
  have r5 := residual _ _ _ (by decide) z5
  rw [ha.unit,ha.last,rem] at r7 r5
  have r : remW x 9 ≤ 4*m*(1-occ x 9-m) := by
    rcases le_total (occ d 7) (occ d 5) with h|h
    · rw [show m = occ d 7 from min_eq_left h]; exact r7
    rw [show m = occ d 5 from min_eq_right h]; exact r5
  refine ⟨m,remW x 9,r,?_,?_⟩
  · have b := incident x hx 9
    rw [unit] at b
    rw [remW,sub_sub_cancel]
    exact b
  intro l hl
  have pos : 0 < 1+l := by linarith only [hl]
  let b := after a 9 l
  obtain ⟨gb,nb,wb,q⟩ := after_all a ha.grade4 9 l (by linarith only [hl])
  rw [ha.unit,ha.last] at nb
  rw [ha.energy,rem] at wb
  have zero : CPair.coeff b 7 5=0 := by
    simp only [b,after,dil_coeff,show ¬((7:Orb)=9 ∨ (5:Orb)=9) by decide,if_false] at z ⊢
    rw [(mul_eq_zero.mp z).resolve_left (by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))),mul_zero]
  let adj (i : Orb) := (occ b i + l*m)/(1+l)
  have reduce (i : Orb) : (1+l)*adj i - l*m = occ b i := by
    rw [show (1+l)*adj i = occ b i+l*m from mul_div_cancel₀ _ pos.ne']
    ring
  have le (i : Orb) (hi : m ≤ occ d i) : adj i ≤ occ a i := by
    apply le_of_mul_le_mul_left _ pos
    have e : occ b i = (1+l)*occ a i - l*occ d i := q i
    linarith only [e,reduce i,mul_le_mul_of_nonneg_left hi hl]
  have low (i : Orb) : 0 ≤ adj i :=
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hl nn)) pos.le
  refine ⟨adj 7,adj 5,joint b 7 5,low 7,(le 7 (min_le_left _ _)).trans a7,
    low 5,(le 5 (min_le_right _ _)).trans a5,?_⟩
  rw [reduce,reduce,←nb,←wb]
  exact common b gb 7 5 (by decide) zero

#print axioms nested_pair
end Range91
