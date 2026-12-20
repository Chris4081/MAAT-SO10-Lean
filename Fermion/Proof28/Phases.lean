import Proof28.Defect

noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 2600000

def Flat (u : CPair) := ∀ i : V,
  prod2 u (firstM i) = prod2 u (secondM i) ∧ prod2 u (firstM i) = prod2 u (thirdM i)

def factors (v : V → ℂ) : CPair :=
  ![v 0*v 1,v 0*v 2,v 0*v 3,v 0*v 4,v 1*v 2,v 1*v 3,v 1*v 4,v 2*v 3,v 2*v 4,v 3*v 4]

def Vertex (u : CPair) := ∃ v : V → ℂ, (∀ i, ‖v i‖ = 1) ∧ u = factors v

lemma chord_zero {a b c : ℝ} {u v w : ℂ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : chord a b c u v w = 0) : u=v ∧ u=w := by
  unfold chord at e
  have ab := mul_pos ha hb
  have ac := mul_pos ha hc
  have l : 0 ≤ a*b*‖u-v‖^2 := by positivity
  have m : 0 ≤ a*c*‖u-w‖^2 := by positivity
  have n : 0 ≤ b*c*‖v-w‖^2 := by positivity
  have l0 : a*b*‖u-v‖^2=0 := by linarith
  have m0 : a*c*‖u-w‖^2=0 := by linarith
  simp only [mul_eq_zero, ab.ne', ac.ne', false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at l0 m0
  exact ⟨l0,m0⟩

lemma flat_top (z : CPair) (h : Feasible (mag z)) (v : cv z = 89/972) :
    Flat (phase z) := by
  have p (i : E) : 0 < mag z i := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro e
    have d := exclude_boundary (mag z) h ⟨i,e.symm⟩
    unfold value at d
    unfold cv at v
    linarith [dominate z]
  exact fun i => chord_zero (mul_pos (p _) (p _)) (mul_pos (p _) (p _))
    (mul_pos (p _) (p _)) (at_top z h v i)

theorem factorization (u : CPair) (unit : ∀ i, ‖u i‖=1) : Flat u ↔ Vertex u := by
  constructor
  · intro h
    have nz (i : E) : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    have h4 : u 0*u 7 = u 1*u 5 ∧ u 0*u 7 = u 2*u 4 := h 4
    have h3 : u 0*u 8 = u 1*u 6 ∧ u 0*u 8 = u 3*u 4 := h 3
    have h2 : u 0*u 9 = u 2*u 6 ∧ u 0*u 9 = u 3*u 5 := h 2
    obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (u 0*u 1/u 4) (n:=2) (by decide)
    have q1 : ‖q‖=1 := by
      have j := congrArg norm hq
      simp only [norm_pow,norm_div,norm_mul,unit,one_mul,div_one] at j
      nlinarith [norm_nonneg q]
    have q0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [q1]; norm_num)
    let v : V → ℂ := ![q,u 0/q,u 1/q,u 2/q,u 3/q]
    refine ⟨v, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [v,unit,q1]
    have aux (x a b : ℂ) (hx : u 0*u 1*x = a*b*u 4) : x = a/q*(b/q) := by
      rw [div_mul_div_comm, ← sq, hq, div_div_eq_mul_div]
      exact (eq_div_iff (mul_ne_zero (nz 0) (nz 1))).mpr (by rw [mul_comm]; exact hx)
    funext i
    fin_cases i
    · exact (mul_div_cancel₀ _ q0).symm
    · exact (mul_div_cancel₀ _ q0).symm
    · exact (mul_div_cancel₀ _ q0).symm
    · exact (mul_div_cancel₀ _ q0).symm
    · exact aux (u 4) (u 0) (u 1) rfl
    · exact aux (u 5) (u 0) (u 2) (by linear_combination u 0 * (h4.2 - h4.1))
    · exact aux (u 6) (u 0) (u 3) (by linear_combination u 0 * (h3.2 - h3.1))
    · exact aux (u 7) (u 1) (u 2) (by linear_combination u 1 * h4.2)
    · exact aux (u 8) (u 1) (u 3) (by linear_combination u 1 * h3.2)
    · exact aux (u 9) (u 2) (u 3) (by
        linear_combination u 1 * h2.2 + u 3 * (h4.2 - h4.1))
  · rintro ⟨v,_,rfl⟩ i
    fin_cases i <;> constructor <;> simp [firstM,secondM,thirdM,prod2,factors] <;> ring

lemma penalty_zero (z : CPair) (h : Vertex (phase z)) : penalty z = 0 := by
  have f : Flat (phase z) := (factorization (phase z) (fun i => ph_unit (z i))).mpr h
  apply Finset.sum_eq_zero
  intro i _
  simp [err,chord,← (f i).1,← (f i).2]

theorem complex_iff (z : CPair) (h : Feasible (mag z)) :
    cv z = 89/972 ↔
    (∃ p : G, rel (mag z) p = witness (Real.sqrt (1/18))) ∧ Vertex (phase z) := by
  constructor
  · intro v
    exact ⟨complex_shape z h v.ge,(factorization _ (fun i => ph_unit (z i))).mp (flat_top z h v)⟩
  · rintro ⟨m,v⟩
    have s := (sharp_nonnegative _ h (fun i => norm_nonneg _)).mpr m
    unfold value at s
    unfold cv
    linarith only [s,phase_identity z,penalty_zero z v]

end PairBox.Free
