import Connect.Disjoint
import Connect.OccSlope
import Connect.SingularOcc
import Connect.SingularMove
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 6300000

/-- Two disjoint blades with nonzero amplitude have combined occupation
    at most 4. At least one of them has a strictly downhill variation. -/
theorem descent (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27) (w : 0 < W x) :
    ∃ (A : Finset Orb) (u : Input), load x A ≠ 0 ∧ occSum x A ≤ 2 ∧
       normalResponse x u ≤ -(8/27)*‖load x A‖^2 ∧ normalResponse x u < 0 := by
  obtain ⟨A,B,h,f,g⟩ := wedge_pair x w
  have two : occSum x A + occSum x B ≤ 4 := disjoint_occ x n A B h
  have ex : ∃ J : Finset Orb, load x J ≠ 0 ∧ occSum x J ≤ 2 := by
    rcases le_or_gt (occSum x A) 2 with t|t
    · exact ⟨A,f,t⟩
    exact ⟨B,g,by linarith only [two,t]⟩
  obtain ⟨J,a,j⟩ := ex
  obtain ⟨u,norm,occ⟩ := occChange x J a
  have d := row_slope x J u p diag (fun t => by rw [norm,n]) occ
  have b := mul_le_mul_of_nonneg_left j (sq_nonneg ‖load x J‖)
  have s := sq_pos_of_pos (norm_pos_iff.mpr a)
  exact ⟨J,u,a,j,by linarith only [b,d],by linarith only [b,d,s]⟩

theorem nonsingular (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) : ∃ u : Input, normalResponse x u ≠ 0 := by
  obtain ⟨U,hu,_,_,_,_,_,diag,_,_,_⟩ := Attack91.frame x n
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu x
  have norm : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu x).trans n
  rw [p] at diag
  have w : 0 < W (Cut16.move U x) := by
    have e := Attack91.score _ norm (p1.trans p)
    unfold W
    linarith only [e,p2,q]
  obtain ⟨_,u,_,_,_,a⟩ := descent _ norm (p1.trans p) (diag.trans (by norm_num)) w
  by_contra! h
  exact a.ne (singularMove x n p h U hu u)

theorem singular_score (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ∀ u, normalResponse x u = 0) : W x = 0 ∧ 972*P₂ x = 58 := by
  have le : 972*P₂ x ≤ 58 := le_of_not_gt (fun z =>
    (nonsingular x n p z).elim (fun u ne => ne (h u)))
  have w : 0 ≤ W x := by rw [W_tensor];unfold wedgeSq;positivity
  have e : 972*P₂ x = 58 + 27*W x := Attack91.score x n p
  constructor <;> linarith only [le,w,e]

theorem multiplier_nonzero (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) {a b : ℝ} (m : Multipliers x a b) : b ≠ 0 := by
  intro z
  have nz : a ≠ 0 := fun e => m.1 (Prod.ext e z)
  obtain ⟨u,nu⟩ := nonsingular x n p q
  exact (mul_ne_zero nz nu) (by simpa only [z,zero_mul,add_zero] using m.2 u)

theorem unique_multiplier (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 58 < 972*P₂ x) (c : Critical x) :
    ∃! k : ℝ, ∀ v, response x v = k * normalResponse x v := by
  obtain ⟨a,b,t,s⟩ := c
  have m : Multipliers x a b := ⟨t,s⟩
  have b0 := multiplier_nonzero x n p q m
  have eq (v : Input) : response x v = (-a/b)*normalResponse x v := by
    apply mul_left_cancel₀ b0
    rw [← mul_assoc,mul_div_cancel₀ _ b0]
    linarith only [m.2 v]
  refine ⟨-a/b,eq,fun k h => ?_⟩
  obtain ⟨u,nu⟩ := nonsingular x n p q
  exact mul_right_cancel₀ nu ((h u).symm.trans (eq u))

end Connect
#check Connect.descent
#print axioms Connect.descent
#check Connect.nonsingular
#print axioms Connect.nonsingular
#check Connect.singular_score
#print axioms Connect.singular_score
#check Connect.multiplier_nonzero
#print axioms Connect.multiplier_nonzero
#check Connect.unique_multiplier
#print axioms Connect.unique_multiplier
