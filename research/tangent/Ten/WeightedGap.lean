import Ten.LocalGap

/- Each local coefficient a_i can be chosen independently up to a common
   upper level L. The trace of the omitted two-form entries is used just
   once, before the estimates on individual orbital occupations. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6300000

def rowCap (x : Input) (i : Orb) := min (rowFirst x i) (t x i * (W x - w x i))

theorem killedTrace (x : Input) : ∑ i, CPair.occ (killed x) i = 2*‖killed x‖^2 := by
  have g : grade 2 (killed x) := CPair.level2 _ (load_grade x)
  simpa only [Nat.cast_ofNat,CPair.occ] using trace_take (killed x) g

theorem weightedLocal (x : Input) (eq : ∑ i, t x i ^ 2 = S x) (i : Orb)
    (a L : ℝ) (ha : 0 < a) (hu : a ≤ L) :
    16*rowFirst x i + (1-a)*‖killed x‖^2 + (L-1)*CPair.occ (killed x) i ≤
      localCost x i + (16*rowCap x i/a + (L-a)*(w x i*t x i)) := by
  have b : ‖contracted x i‖^2 ≤ rowCap x i := contractNorm x eq i
  apply le_of_mul_le_mul_left _ ha
  have test := mul_le_mul_of_nonneg_left (killedOcc x i) (mul_nonneg ha.le (sub_nonneg.mpr hu))
  have c : a*(16*rowCap x i/a) = 16*rowCap x i := by field_simp
  linarith only [localYoung x eq i a ha.le,b,test,c]

theorem weightedGap (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (a : Orb → ℝ) (L : ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ L) :
    (16 + 2*L - ∑ i, a i)*‖killed x‖^2 ≤
      ∑ i, (16*rowCap x i/a i + (L-a i)*(w x i*t x i)) := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  have f := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    weightedLocal x eq i (a i) L (ha i).1 (ha i).2
  have g : ∑ i, localCost x i = 16*(∑ i, rowFirst x i) - 8*‖killed x‖^2 := by
    unfold localCost killed
    rw [CPair.gap_sum _ (load_grade x)]
    simp_rw [downMoment x eq]
    norm_num
    ring
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Orb = 10 from rfl,nsmul_eq_mul,←Finset.mul_sum,killedTrace,
    Finset.sum_add_distrib,g] at f
  push_cast at f
  linarith only [f]

def charge (x : Input) (b : Orb → ℝ) := ∑ i, rowCap x i / b i
def rowPenalty (x : Input) (b : Orb → ℝ) := ∑ i, (1-b i)*(w x i*t x i)

theorem weightedScale (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (b : Orb → ℝ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (L : ℝ) (hl : 0 < L) :
    16*L*‖killed x‖^2 ≤ 16*charge x b +
      L^2*(((∑ i, b i)-2)*‖killed x‖^2 + rowPenalty x b) := by
  have f := mul_le_mul_of_nonneg_left (weightedGap x p dg (fun i => L*b i) L
    (fun i => ⟨mul_pos hl (hb i).1,mul_le_of_le_one_right hl.le (hb i).2⟩)) hl.le
  have term (i : Orb) : L*(16*rowCap x i/(L*b i) + (L-L*b i)*(w x i*t x i)) =
      16*(rowCap x i/b i) + L^2*((1-b i)*(w x i*t x i)) := by
    have bi := (hb i).1
    field_simp
  have et : L*(∑ i, (16*rowCap x i/(L*b i) + (L-L*b i)*(w x i*t x i))) =
      16*charge x b + L^2*rowPenalty x b := by
    unfold charge rowPenalty
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => term i
  rw [←Finset.mul_sum,et] at f
  linarith only [f]

theorem weightedDisc (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (b : Orb → ℝ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1) :
    4*(‖killed x‖^2)^2 ≤ charge x b * (((∑ i, b i)-2)*‖killed x‖^2 + rowPenalty x b) := by
  let d := ((∑ i, b i)-2)*‖killed x‖^2 + rowPenalty x b
  have pos : 0 ≤ charge x b := by
    refine Finset.sum_nonneg fun i _ => div_nonneg (le_min ?_ ?_) (hb i).1.le
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (missing_nonneg _ _ _)
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (weight_le x i))
  have h (L : ℝ) : 0 ≤ d*(L*L) + (-(16*‖killed x‖^2))*L + 16*charge x b := by
    unfold d
    rcases lt_trichotomy 0 L with lt|z|gt
    · linarith only [weightedScale x p dg b hb L lt]
    · subst L
      linarith only [pos]
    · linarith only [weightedScale x p dg b hb (-L) (neg_pos.mpr gt),
        mul_nonpos_of_nonpos_of_nonneg gt.le (sq_nonneg ‖killed x‖)]
  have q := discrim_le_zero h
  unfold discrim d at q
  linarith only [q]

end Ten
#check Ten.killedTrace
#print axioms Ten.killedTrace
#check Ten.weightedLocal
#print axioms Ten.weightedLocal
#check Ten.weightedGap
#print axioms Ten.weightedGap
#check Ten.weightedScale
#print axioms Ten.weightedScale
#check Ten.weightedDisc
#print axioms Ten.weightedDisc
