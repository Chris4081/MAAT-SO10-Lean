import New91.Cost
import New91.Scalar

/-! Any normalized complex four-form with a sufficiently large exterior
square has a strict upper bound on the total occupation of the first five
orbitals. No assumption of paired amplitudes or natural coordinates. -/
noncomputable section
namespace New91
open Fock16 Purity16 Finset
set_option maxHeartbeats 1300000

theorem top5 (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1) (w r : ℝ)
    (hw : w ≤ CPair.wt (CPair.coeff x))
    (left : 2*(5/4+(11/16)*(4-r))^2 + ((15/8)*(4-r))^2 < 10*w)
    (mid : 2*(5/4+(7/8)*(4-r))^2 + ((3/2)*(4-r))^2 < 10*w)
    (right : 2*(5/4+(11/12)*(4-r))^2 + ((4/3)*(4-r))^2 < 10*w) :
    CPair.occ x 0 + CPair.occ x 1 + CPair.occ x 2 + CPair.occ x 3 + CPair.occ x 4 < r := by
  have eq : S x = CPair.occ x 0 + CPair.occ x 1 + CPair.occ x 2 + CPair.occ x 3 +
      CPair.occ x 4 := by
    simp only [S,Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc]
    rfl
  rw [← eq]
  by_contra! hS
  obtain ⟨a,b,c,d,e,f⟩ := budgets x hx h
  have m := scalar (A x) (B x) (4-r) w a b (by linarith only [c,hS]) (by linarith only [d,hS])
    (by linarith only [e,hS]) (by linarith only [f,hS]) left mid right
  have q : 10*CPair.wt (CPair.coeff x) ≤ 2*(A x)^2+(B x)^2 := energy x
  linarith only [m,q,hw]

theorem five91 (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (hw : 11/9 ≤ CPair.wt (CPair.coeff x)) :
    CPair.occ x 0 + CPair.occ x 1 + CPair.occ x 2 + CPair.occ x 3 + CPair.occ x 4 < 2.923051 := by
  exact top5 x hx h (11/9) 2.923051 hw (by norm_num) (by norm_num) (by norm_num)

end New91
#print axioms New91.top5
#print axioms New91.five91
