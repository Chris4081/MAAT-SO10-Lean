import SymCheck.Attained

/- Finite permutation averages for the free occupation problem. -/
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 3000000
abbrev V := Fin 5
abbrev G := Equiv.Perm V
def N (x : PairAmp) := ∑ i, x i ^ 2
def D (x : PairAmp) := ∑ i, degree x i ^ 2
def Feasible (x : PairAmp) := N x = 1 ∧ 27 * D x = 28
def edge (x : PairAmp) : V → V → ℝ :=
 ![![0, x 0, x 1, x 2, x 3], ![x 0, 0, x 4, x 5, x 6],
   ![x 1, x 4, 0, x 7, x 8], ![x 2, x 5, x 7, 0, x 9], ![x 3, x 6, x 8, x 9, 0]]
def rel (x : PairAmp) (p : G) : PairAmp :=
 ![edge x (p 0) (p 1), edge x (p 0) (p 2), edge x (p 0) (p 3), edge x (p 0) (p 4),
   edge x (p 1) (p 2), edge x (p 1) (p 3), edge x (p 1) (p 4),
   edge x (p 2) (p 3), edge x (p 2) (p 4), edge x (p 3) (p 4)]
theorem flip (x : PairAmp) (i j : V) : edge x i j = edge x j i := by
  fin_cases i <;> fin_cases j <;> rfl
theorem diag (x : PairAmp) (i : V) : edge x i i = 0 := by
  fin_cases i <;> rfl
theorem edge_rel (x : PairAmp) (p : G) (i j : V) :
    edge (rel x p) i j = edge x (p i) (p j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diag x _).symm | exact flip x _ _
theorem act (x : PairAmp) (p q : G) : rel (rel x p) q = rel x (p*q) := by
  rw [rel]
  simp only [edge_rel]
  rfl
theorem unit (x : PairAmp) : rel x 1 = x := by
  funext i; fin_cases i <;> rfl
def M (x : PairAmp) (f : PairAmp → ℝ) := ∑ p : G, f (rel x p)
theorem move (x : PairAmp) (p : G) (f g : PairAmp → ℝ)
    (h : ∀ y, f (rel y p) = g y) : M x g = M x f := by
  unfold M
  rw [← Equiv.sum_comp (Equiv.mulRight p) (fun q => f (rel x q))]
  apply Finset.sum_congr rfl
  intro q _
  exact (h (rel x q)).symm.trans (congrArg f (act x q p))
theorem add (x : PairAmp) (f g : PairAmp → ℝ) :
    M x (fun y => f y + g y) = M x f + M x g := Finset.sum_add_distrib
theorem scale (x : PairAmp) (c : ℝ) (f : PairAmp → ℝ) :
    M x (fun y => c * f y) = c * M x f := (Finset.mul_sum ..).symm
theorem sq_bound (x : PairAmp) (f : PairAmp → ℝ) :
    f x ^ 2 ≤ M x (fun y => f y ^ 2) := by
  have a : (f (rel x 1))^2 ≤ M x (fun y => f y ^ 2) :=
    Finset.single_le_sum (f := fun p : G => f (rel x p)^2)
      (fun p _ => sq_nonneg _) (Finset.mem_univ _)
  rwa [unit] at a
theorem each_sq (x : PairAmp) (p : G) (f : PairAmp → ℝ) :
    f (rel x p)^2 ≤ M x (fun y => f y ^ 2) :=
    Finset.single_le_sum (f := fun p : G => f (rel x p)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
theorem mass_pos (x : PairAmp) : 0 < M x (fun _ => 1) := by
  have h := sq_bound x (fun _ => 1)
  norm_num at h
  exact lt_of_lt_of_le zero_lt_one h
end PairBox.Free
