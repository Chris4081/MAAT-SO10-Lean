import FreeL.Differential
import FreeL.Complex
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 3200000
theorem occupations (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x) :
    ∃ p : G, degree (rel x p) = ![2/3,2/3,2/9,2/9,2/9] ∧
        admissible (rel x p) (8/3) := by
  obtain ⟨p,hp⟩ := rigid x h w
  have sq (i) : rel x p i ^ 2 = witness (Real.sqrt (1/18)) i ^ 2 := by
    exact (sq_abs _).symm.trans (congrArg (fun z : ℝ => z^2) (congrFun hp i))
  have he : degree (rel x p) = ![2/3,2/3,2/9,2/9,2/9] := by
    funext j
    fin_cases j <;> simp [degree, sq,witness,mul_pow] <;> norm_num
  obtain ⟨n,d,_⟩ := invariants x p
  refine ⟨p,he,n.trans h.1,?_,?_⟩
  · change 27 * D (rel x p) = 28
    rw [d]; exact h.2
  · rw [he]; norm_num

/- Explicit open patch. Positivity and x₀ > 1/2 distinguish this representative. -/
theorem strict_patch (x : PairAmp) (h : Feasible x) (pos : ∀ i, 0 < x i)
    (hi : 1/2 < x 0) (ne : x ≠ witness (Real.sqrt (1/18))) : value x < 89/972 := by
  by_contra! hge
  unfold value at hge
  have w : 31/27 ≤ W x := by linarith
  have f : x 0 ^ 2 = 1/2 := by
    rcases levels x h w 0 with a|a
    · exact a
    · nlinarith
  have g : ∀ i : Fin 10, i ≠ 0 → x i = Real.sqrt (1/18) := by
    intro i e
    rw [← others x h w 0 f i e, Real.sqrt_sq (pos i).le]
  have z : x 0 = 3 * Real.sqrt (1/18) := by
    have s : (3*Real.sqrt (1/18))^2 = (x 0)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num), f]; norm_num
    exact (Real.sqrt_sq (pos 0).le).symm.trans (by rw [← s,Real.sqrt_sq (by positivity)])
  apply ne
  funext i
  fin_cases i
  · exact z
  all_goals exact g _ (by decide)

theorem candidate_multipliers (t : ℝ) (s : t^2=1/18) (a b : ℝ)
    (h : normal (witness t) a b 0 = 0) : a = 29/18 ∧ b = -1 := by
  have z : t ≠ 0 := by intro e; rw [e] at s; norm_num at s
  have he (i : Fin 10) : (normal (witness t) a b 0 i) -
      (normal (witness t) (29/18) (-1) 0 i) = 0 := by rw [h,candidate t s]; simp
  have v0 := he 0
  have v1 := he 1
  simp [normal,witness,degree,mul_pow,s] at v0 v1
  have A : (a-29/18+(4/3)*(b+1))*t = 0 := by linarith only [v0]
  have B : (a-29/18+(8/9)*(b+1))*t = 0 := by linarith only [v1]
  have u := (mul_eq_zero.mp A).resolve_right z
  have v := (mul_eq_zero.mp B).resolve_right z
  constructor <;> linarith

theorem all_free_L :
    IsGreatest {p : ℝ | ∃ x : PairAmp, (∃ L : ℝ, admissible x L) ∧ value x = p} (89/972) := by
  have eq (x : PairAmp) : (∃ L : ℝ, admissible x L) ↔ Feasible x := by
    constructor
    · rintro ⟨_,u,v,_⟩; exact ⟨u,v⟩
    · intro h; exact ⟨_,h.1,h.2,rfl⟩
  simp_rw [eq]
  exact sharp_free

end PairBox.Free
