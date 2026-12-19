import MAATSO10.TailMass

/-! The three contributions of the head part and the quadratic part
of degree two in the last three axes. -/
noncomputable section
namespace MAAT.Fock.Tail
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

lemma pure7 (X : Four) (i j k : Bool) : Pure (piece X i j k) 7 i := by
  intro s h
  simp [piece,part_at,h]

lemma pure8 (X : Four) (i j k : Bool) : Pure (piece X i j k) 8 j := by
  intro s h
  simp [piece,part_at,h]

lemma pure9 (X : Four) (i j k : Bool) : Pure (piece X i j k) 9 k := by
  intro s h
  simp [piece,part_at,h]

def collect (F : Bool → Bool → Bool → Space) : Space := fun s => bits s F s

lemma collect_one (F : Bool → Bool → Bool → Space) :
    mass 1 (collect F) ≤ en (F true false false) + en (F false true false) +
      en (F false false true) := by
  simp only [mass,en,br,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 := mul_self_nonneg (F true false false s)
  have h2 := mul_self_nonneg (F false true false s)
  have h3 := mul_self_nonneg (F false false true s)
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s <;>
    norm_num [degree,collect,bits,wt,h,i,j] <;> linarith only [h1,h2,h3]

lemma collect_two (F : Bool → Bool → Bool → Space) :
    mass 2 (collect F) ≤ en (F false true true) + en (F true false true) +
      en (F true true false) := by
  simp only [mass,en,br,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 := mul_self_nonneg (F false true true s)
  have h2 := mul_self_nonneg (F true false true s)
  have h3 := mul_self_nonneg (F true true false s)
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s <;>
    norm_num [degree,collect,bits,wt,h,i,j] <;> linarith only [h1,h2,h3]

lemma collect_three (F : Bool → Bool → Bool → Space) :
    mass 3 (collect F) ≤ en (F true true true) := by
  simp only [mass,en,br]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s <;>
    norm_num [degree,collect,bits,wt,h,i,j,mul_self_nonneg]

lemma one (X : Four) : m X 1 ≤ 4*a X*b X := by
  rw [first_eq]
  refine (collect_one (f X)).trans ?_
  unfold a b atom f
  simp only [mul_add]
  exact add_le_add (add_le_add
    (missing_product (by decide : (7:Axis) ≠ 8) (pure7 X _ _ _) (pure7 X _ _ _) (pure8 X _ _ _) (pure8 X _ _ _))
    (missing_product (by decide : (8:Axis) ≠ 7) (pure8 X _ _ _) (pure8 X _ _ _) (pure7 X _ _ _) (pure7 X _ _ _)))
    (missing_product (by decide : (9:Axis) ≠ 7) (pure9 X _ _ _) (pure9 X _ _ _) (pure7 X _ _ _) (pure7 X _ _ _))

lemma two (X : Four) : p X 2 ≤ 4*a X*c X := by
  refine (collect_two (f X)).trans ?_
  unfold a c atom f
  simp only [mul_add]
  exact add_le_add (add_le_add
    (missing_product (by decide : (8:Axis) ≠ 7) (pure8 X _ _ _) (pure8 X _ _ _) (pure7 X _ _ _) (pure7 X _ _ _))
    (missing_product (by decide : (7:Axis) ≠ 8) (pure7 X _ _ _) (pure7 X _ _ _) (pure8 X _ _ _) (pure8 X _ _ _)))
    (missing_product (by decide : (7:Axis) ≠ 9) (pure7 X _ _ _) (pure7 X _ _ _) (pure9 X _ _ _) (pure9 X _ _ _))

lemma three (X : Four) : p X 3 ≤ 4*a X*d X := by
  refine (collect_three (f X)).trans ?_
  exact triple_product (by decide : (7:Axis) ≠ 8) (by decide : (7:Axis) ≠ 9) (by decide)
    (pure7 X _ _ _) (pure7 X _ _ _) (pure8 X _ _ _) (pure9 X _ _ _)

lemma pairs (X : Four) : 3*q X 2 ≤ 4*(b X)^2 := by
  let i := atom X true false false
  let j := atom X false true false
  let k := atom X false false true
  have cap : q X 2 ≤ 4*k*j + 4*k*i + 4*j*i := by
    refine (collect_two (g X)).trans ?_
    exact add_le_add (add_le_add
      (missing_product (by decide : (8:Axis) ≠ 7) (pure8 X _ _ _) (pure8 X _ _ _) (pure7 X _ _ _) (pure7 X _ _ _))
      (missing_product (by decide : (7:Axis) ≠ 8) (pure7 X _ _ _) (pure7 X _ _ _) (pure8 X _ _ _) (pure8 X _ _ _)))
      (missing_product (by decide : (7:Axis) ≠ 9) (pure7 X _ _ _) (pure7 X _ _ _) (pure9 X _ _ _) (pure9 X _ _ _))
  change 3*q X 2 ≤ 4*(i+j+k)^2
  linarith only [cap,sq_nonneg (i-j),sq_nonneg (i-k),sq_nonneg (j-k)]

end MAAT.Fock.Tail
