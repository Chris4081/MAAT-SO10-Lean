import MAATSO10.NinthLimit

/-! A scalar obstruction that also survives the strengthened deletion bound. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def nextT (i : Axis) : ℝ := if i.val < 4 then 3/4 else 1/6
def nextW (i : Axis) : ℝ := if i.val < 4 then 10/9 else 22/27

lemma next_axis : AxisData 1 (0.56^2) (19/12) (7/6) nextT ∧
    AxisProfile 1 (7/6) nextT nextW ∧
    (∀ i, 2*((7/6)-nextW i) ≤ (19/12)-(8-6*nextT 0)*nextT i+4*(nextT i)^2) ∧
    ∀ i, 8*((7/6)-nextW i) ≤ 4*((19/12)-nextT i*(1-nextT i)) := by
  have ht : Antitone nextT := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [nextT,Fin.succ,Fin.castSucc]
  refine ⟨⟨ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals first
    | rw [sum_axes]; norm_num [nextW]
    | intro i; fin_cases i <;> norm_num [nextW,nextT]
    | norm_num [nextT]

theorem next_003 :
    let d := Real.sqrt (0.6864)
    Seven 1 2 (-2) 0.56 d 0.4 ∧ eighthBound 1 2 0.56 ∧
      ((19/12):ℝ)+4*0.56^2*(3*|(0.4:ℝ)|-2*(0.6864)) ≤ 2 ∧
      NinthData 1 2 0.56 0.4 (19/12) (7/6) ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 = -0.0086231016138439 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (0.6864)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = 0.6864 := Real.sq_sqrt (by norm_num)
  have hm : 0.8 ≤ d := by nlinarith only [hd,hs]
  have hc : |(-2:ℝ)| ≤ 3*0.56*d^2+5.59*d^3 := by
    rw [show d^3=d^2*d by ring,hs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hm]
  dsimp only
  generalize he : Real.sqrt (0.6864) = v
  unfold d at hd hs hc
  rw [he] at hd hs hc
  refine ⟨⟨⟨?_,hd,?_,?_,?_,hc,?_,?_⟩,?_,?_⟩,?_,?_,
    ⟨⟨nextT,nextW,next_axis.1,next_axis.2.1⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [seventhBound,eighthBound,hs,max_def,Benchmark.a,Benchmark.b]

end MAAT.Cone
