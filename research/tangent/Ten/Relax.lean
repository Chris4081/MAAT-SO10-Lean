import Ten.Reduction
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

/- These row inputs are independent real numbers. They do not purport
   to be the exterior square of any field. -/
def relaxed (r : ℝ) (i : Orb) := if PairLift.block i < 2 then 1/9 else 25/81+r/3

theorem scalar_fake (r : ℝ) (hr : 0 < r) (cap : r < 1/20) :
    let W' := 31/27+r
    let k := -(243/40)*r
    (89 < 58+27*W' ∧ 58+27*W' < 907/10) ∧ |k| < 67/10 ∧
    (∑ i, relaxed r i) = 2*W' ∧
    (∀ i, 0 ≤ relaxed r i ∧ relaxed r i ≤ (1-t starState i)^2 ∧
      (9-k)*h starState i = 9*t starState i*W' - 9/2*(W'-relaxed r i)) ∧
    (W' - mu k*(8/3-56/27))^2*(1/2) - (25/27+r)*(1/6) = r/6+9/50*r^2 ∧
    0 < r/6+9/50*r^2 := by
  dsimp only
  refine ⟨⟨by linarith only [hr], by linarith only [cap]⟩,
    abs_lt.mpr ⟨by linarith only [cap],by linarith only [hr]⟩,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [Fin.sum_univ_succ,relaxed,PairLift.block]
    ring
  · intro i
    rw [←phStar,phT _ _ (by norm_num) (Real.sq_sqrt (by norm_num)),
      phH _ _ (by norm_num) (Real.sq_sqrt (by norm_num))]
    unfold relaxed
    split_ifs
    all_goals exact ⟨by linarith only [hr],by linarith only [cap],by ring⟩
  · unfold mu
    ring
  · linarith only [hr,sq_nonneg r]

/- Even without using the special solution at the reference spectrum,
   the omitted mass data contradict the full Euler equation on one blade. -/
theorem incompatible (r : ℝ) (hr : 0 < r) (cap : r < 1/20) (x : Input)
    (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (s : Slope x (-(243/40)*r)) (j : Fin 210)
    (a : ‖x j‖^2 = 1/2) (d : disjointMass x j = 1/6)
    (l : occSum x (numbering j).val = 8/3)
    (w' : W x = 31/27+r) (m : outsideMass x j = 25/27+r) : False := by
  obtain ⟨_,_,_,_,eq,pos⟩ := scalar_fake r hr cap
  have b := bladeBound x n p dg _ s j
  rw [a,d,m,bladeWeight,l,w'] at b
  unfold mu at eq
  linarith only [eq,b,pos]

end Ten
#check Ten.scalar_fake
#print axioms Ten.scalar_fake
#check Ten.incompatible
#print axioms Ten.incompatible
