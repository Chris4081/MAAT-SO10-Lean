import MAATSO10.NinthResult

/-! Exact scalar counterexample, including all ten incident masses.
The existence of a four-form with these data is not assumed. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def exampleT (i : Axis) : ℝ :=
  if i.val < 4 then 0.75 else if i.val < 6 then 0.25 else if i.val = 6 then 0.20 else 0.10
def exampleW (i : Axis) : ℝ :=
  if i.val < 6 then 1.10 else if i.val = 6 then 0.90 else 0.46

lemma check_axis : AxisData 1 ((1/2)^2) 1.555 1.11 exampleT ∧
    AxisProfile 1 1.11 exampleT exampleW ∧
    ∀ i, 8*(1.11-exampleW i) ≤ 4*(1.555-exampleT i*(1-exampleT i)) := by
  have ht : Antitone exampleT := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [exampleT,Fin.succ,Fin.castSucc]
  refine ⟨⟨ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals first
    | rw [sum_axes]; norm_num [exampleW]
    | intro i; fin_cases i <;> norm_num [exampleW,exampleT]
    | norm_num [exampleT]

theorem obstruction_003 :
    let d := Real.sqrt (3/4)
    Seven 1 2 (-2) (1/2) d (1/2) ∧ eighthBound 1 2 (1/2) ∧
      (1.555:ℝ)+4*(1/2)^2*(3*|(1/2:ℝ)|-2*(3/4)) ≤ 2 ∧
      NinthData 1 2 (1/2) (1/2) 1.555 1.11 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 = -0.0086231016138439 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (3/4)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = 3/4 := Real.sq_sqrt (by norm_num)
  have hm : 0.8 ≤ d := by nlinarith only [hd,hs]
  have hc : |(-2:ℝ)| ≤ 3*(1/2)*d^2+5.59*d^3 := by
    rw [show d^3=d^2*d by ring,hs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hm]
  dsimp only
  generalize he : Real.sqrt (3/4) = v
  unfold d at hd hs hc
  rw [he] at hd hs hc
  refine ⟨⟨⟨?_,hd,?_,?_,?_,hc,?_,?_⟩,?_,?_⟩,?_,?_,
    ⟨⟨exampleT,exampleW,check_axis.1,check_axis.2.1⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [seventhBound,eighthBound,hs,max_def,Benchmark.a,Benchmark.b]

end MAAT.Cone
