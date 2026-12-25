import Ten.UpperGap

/- The signed defect is a weighted graph Laplacian of the occupations.
   Double counting both orientations is built into edgeCost. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6300000

def edgeCost (x : Input) := ∑ i, ∑ j, (t x i - t x j)^2 * missing x i j

theorem edgeEnergy (x : Input) :
    edgeCost x = 2*∑ i, t x i * imbalance x i := by
  let f (i j : Orb) := t x i * ((t x i - t x j)*missing x i j)
  have terms (i : Orb) : (∑ j, f i j) = t x i * imbalance x i := by
    unfold f imbalance rowFirst
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,missing_row]
  have sym : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have pair (i j : Orb) : (t x i - t x j)^2 * missing x i j = f i j + f j i := by
    unfold f
    rw [missing_sym x j i]
    ring
  unfold edgeCost
  simp only [pair, Finset.sum_add_distrib]
  rw [sym,←two_mul]
  simp_rw [terms]

theorem edgeRange (x : Input) (l u : ℝ) (r : ∀ i, l ≤ t x i ∧ t x i ≤ u) :
    edgeCost x ≤ (u-l)*(∑ i, |imbalance x i|) := by
  have f : (∑ i, (2*(t x i*imbalance x i) - (u+l)*imbalance x i)) ≤
      ∑ i, (u-l)*|imbalance x i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total 0 (imbalance x i) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_le_mul_of_nonneg_right (r i).2 h]
    · rw [abs_of_nonpos h]
      linarith only [mul_le_mul_of_nonpos_right (r i).1 h]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    balanceSum,mul_zero,sub_zero] at f
  rwa [edgeEnergy]

theorem killRange (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (l u : ℝ) (r : ∀ i, l ≤ t x i ∧ t x i ≤ u) :
    (u-l)*‖CPair.kill (CPair.polar (load x)) (load x)‖^2 + edgeCost x ≤
      (u-l)*(2*(∑ i, t x i*(W x - w x i))) := by
  have nn := sub_nonneg.mpr ((r 0).1.trans (r 0).2)
  linarith only [edgeRange x l u r,mul_le_mul_of_nonneg_left (killImbalance x p dg) nn]

theorem killEdge (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 + edgeCost x ≤
      2*(∑ i, t x i*(W x - w x i)) := by
  have r (i : Orb) : 0 ≤ t x i ∧ t x i ≤ 1 := by
    have e := CPair.putnorm (load x) i
    rw [load_norm,show ∑ j, ‖x j‖^2 = 1 from n] at e
    exact ⟨sq_nonneg _,sub_nonneg.mp (e ▸ sq_nonneg _)⟩
  simpa only [sub_zero,one_mul] using killRange x p dg 0 1 r

theorem strictEdge (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (i j : Orb) (unequal : t x i ≠ t x j) (active : 0 < missing x i j) :
    ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 <
      2*(∑ a, t x a*(W x - w x a)) := by
  have pos : 0 < edgeCost x := by
    unfold edgeCost
    have nn (a b : Orb) (_ : b ∈ Finset.univ) : 0 ≤ (t x a - t x b)^2 * missing x a b :=
      mul_nonneg (sq_nonneg _) (missing_nonneg _ _ _)
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr unequal)) active)
      ((Finset.single_le_sum (nn i) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (nn a)) (Finset.mem_univ i)))
  linarith only [pos,killEdge x n p dg]

end Ten
#check Ten.edgeEnergy
#print axioms Ten.edgeEnergy
#check Ten.edgeRange
#print axioms Ten.edgeRange
#check Ten.killRange
#print axioms Ten.killRange
#check Ten.killEdge
#print axioms Ten.killEdge
#check Ten.strictEdge
#print axioms Ten.strictEdge
