import FreeL.Rigid
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 4200000
abbrev CPair := Fin 10 → ℂ
def mag (z : CPair) : PairAmp := fun i => ‖z i‖
def hafC (x : CPair) : Fin 5 → ℂ := ![x 4*x 9 + x 5*x 8 + x 6*x 7,
  x 1*x 9 + x 2*x 8 + x 3*x 7,
  x 0*x 9 + x 2*x 6 + x 3*x 5,
  x 0*x 8 + x 1*x 6 + x 3*x 4,
  x 0*x 7 + x 1*x 5 + x 2*x 4]
def cw (z : CPair) := 4 * ∑ i, ‖hafC z i‖^2
def cv (z : CPair) := (cw z + 58/27)/36
lemma triangle (a b c d e f : ℂ) :
    ‖a*b+c*d+e*f‖ ≤ ‖a‖*‖b‖+‖c‖*‖d‖+‖e‖*‖f‖ := by
  simpa only [norm_mul] using (norm_add_le (a*b+c*d) (e*f)).trans
    (add_le_add_right (norm_add_le (a*b) (c*d)) ‖e*f‖)
theorem dominate (z : CPair) : cw z ≤ W (mag z) := by
  unfold cw W
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  fin_cases i <;> simp [hafC,haf,mag] <;> apply triangle

lemma realMag (x : PairAmp) : mag (fun i => (x i : ℂ)) = fun i => |x i| := by
  funext i; simp [mag]
lemma embed (x : PairAmp) : cv (fun i => (x i : ℂ)) = value x := by
  have hh (i : Fin 5) : hafC (fun i => (x i : ℂ)) i = (haf x i : ℂ) := by
    fin_cases i <;> simp [hafC,haf]
  unfold cv cw value W
  simp [hh]
theorem complex_max :
    IsGreatest {p : ℝ | ∃ z : CPair, Feasible (mag z) ∧ cv z = p} (89/972) := by
  constructor
  · let t := Real.sqrt (1/18)
    obtain ⟨⟨hn,hd,_⟩,he⟩ := model t (Real.sq_sqrt (by norm_num))
    refine ⟨fun i => (witness t i : ℂ),?_,(embed _).trans he⟩
    have pos : ∀ i, 0 ≤ witness t i := by
      intro i; fin_cases i <;> simp [witness,t]
    rw [realMag,show (fun i => |witness t i|) = witness t from funext (fun i => abs_of_nonneg (pos i))]
    exact ⟨hn,hd⟩
  · rintro p ⟨z,h,rfl⟩
    unfold cv
    linarith [dominate z,boundW (mag z) h]

theorem complex_shape (z : CPair) (h : Feasible (mag z)) (v : 89/972 ≤ cv z) :
    ∃ p : G, rel (mag z) p = witness (Real.sqrt (1/18)) := by
  unfold cv at v
  exact positive_shape _ h (by linarith [dominate z]) fun _ => norm_nonneg _

end PairBox.Free
