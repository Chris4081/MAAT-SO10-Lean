import Orbit89.Ledger

/- Necessity of the incident term in Orbit89.target_iff. The counterexample
   is an actual four-blade superposition in the natural frame. It lies
   strictly below score 89 and therefore does not refute global optimality. -/
noncomputable section
namespace Orbit89.Counter
open Purity16 Paper16 PairLift PairBox FourCut
open DeletionFock16 (mass first miss)
set_option maxHeartbeats 8500000
set_option maxRecDepth 9000

def chart (a b c : ℝ) : PairAmp := ![a,b,0,0,0,b,0,c,0,0]

theorem chart_w (a b c : ℝ) :
    CPair.wt (CPair.coeff (state (chart a b c))) = 4*(a*c+b^2)^2 := by
  rw [CPair.weight,PairLift.exterior]
  simp [PairBox.W,haf,chart,Fin.sum_univ_succ]
  ring

theorem chart_shrink (a b c : ℝ) :
    shrink (state (chart a b c)) = state (chart (a/3) b c) := by
  ext s : 1
  rw [shrink_apply]
  by_cases hs : ∃ i, blade i = s
  · obtain ⟨i,rfl⟩ := hs
    have ms : miss first (blade i) = 0 ↔ i = 0 := by fin_cases i <;> decide +kernel
    simp only [at_blade,ms]
    fin_cases i <;> norm_num [chart]
  · push Not at hs
    rw [outside _ _ hs,outside _ _ hs]
    simp

theorem chart_a (a b c : ℝ) :
    mass first (state (chart a b c)) 0 = a^2 := by
  rw [DeletionFock16.mass,sum_on (chart a b c) _ (by intro s h; simp [h])]
  have ms (i : Fin 10) : miss first (blade i) = 0 ↔ i = 0 := by fin_cases i <;> decide +kernel
  simp [ms,at_blade,chart,Complex.norm_real,Real.norm_eq_abs]

theorem density (v : PairAmp) : CPair.Diagonal (state v) := by
  intro i j ne
  have r := PairLift.entry v i j
  rw [loaded,if_neg ne] at r
  exact (mul_eq_zero.mp r).resolve_left (by norm_num)

theorem omitted :
    ∃ z : Input, (∑ i, ‖z i‖^2) = 1 ∧ P₁ z = 7/54 ∧ 972*P₂ z < 89 ∧
      let x := load z
      Fock16.grade 4 x ∧ ‖x‖^2 = 1 ∧ CPair.Diagonal x ∧ Antitone (CPair.occ x) ∧
      (∑ i, CPair.occ x i ^ 2) = 56/27 ∧
      vectorError x/10 + topCost x + 3/100 < required x ∧ required x < totalCost x ∧
      let t := Real.sqrt (1/243)
      z = lift (chart (2*Real.sqrt t) (Real.sqrt ((1-5*t)/2)) (Real.sqrt t)) ∧
      972*P₂ z = 58+27*(1-t)^2 ∧ incidentCost (shrink x) = 1139/2187 - 10*t/3 ∧
      required x - (vectorError x/10 + topCost x) = 824/2187 - 16*t/3 := by
  let t := Real.sqrt (1/243)
  let c := Real.sqrt t
  let b := Real.sqrt ((1-5*t)/2)
  let v := chart (2*c) b c
  have ts : t^2 = 1/243 := Real.sq_sqrt (by norm_num)
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have tl : t < 0.065 := by nlinarith only [ts]
  have cs : c^2 = t := Real.sq_sqrt tn
  have bs : b^2 = (1-5*t)/2 := Real.sq_sqrt (by linarith only [tl])
  have deg : degree v = ![(1+3*t)/2,(1+3*t)/2,(1-3*t)/2,(1-3*t)/2,0] := by
    funext j
    fin_cases j <;> simp [degree,v,chart,mul_pow,cs,bs] <;> ring
  have norm : (∑ i, ‖lift v i‖^2) = 1 := by
    rw [PairLift.norm_sq]
    simp [Fin.sum_univ_succ,v,chart,mul_pow,cs,bs]
    ring
  have n : ‖state v‖^2 = 1 := by rw [← loaded,load_norm,norm]
  have u : (∑ i, degree v i ^ 2) = 28/27 := by
    rw [deg]
    simp [Fin.sum_univ_succ]
    linarith only [ts]
  have p : P₁ (lift v) = 7/54 := by linarith only [u,PairLift.totalSq v]
  have occ (i : Orb) : CPair.occ (state v) i = degree v (PairLift.block i) :=
    PairLift.occupation v i
  have anti : Antitone (CPair.occ (state v)) := by
    have h : Antitone (degree v) := by
      rw [deg]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith only [tn,tl]
    have ord : ∀ i j, i ≤ j → PairLift.block i ≤ PairLift.block j := by decide +kernel
    intro i j hij
    rw [occ,occ]
    exact h (ord _ _ hij)
  have tr : (∑ i, CPair.occ (state v) i ^ 2) = 56/27 := by
    simp only [occ]
    simp [Fin.sum_univ_succ,PairLift.block] at u ⊢
    linarith only [u]
  have L : FourCut.occupation (state v) = 2+6*t := by
    simp only [FourCut.occupation,occ,deg,Fin.sum_univ_four]
    change (1+3*t)/2 + (1+3*t)/2 + (1+3*t)/2 + (1+3*t)/2 = _
    ring
  have a : mass first (state v) 0 = 4*t := by rw [chart_a,mul_pow,cs];ring
  have wt : CPair.wt (CPair.coeff (state v)) = (1-t)^2 := by
    rw [chart_w,bs,mul_assoc,← pow_two,cs]
    ring
  have wt' : CPair.wt (CPair.coeff (shrink (state v))) = (1-11*t/3)^2 := by
    rw [chart_shrink,chart_w,bs,div_mul_eq_mul_div,mul_assoc,← pow_two,cs]
    ring
  have h := ledger _ (graded v) n tr
  rw [wt] at h
  have cost : incidentCost (shrink (state v)) = 1139/2187 - 10*t/3 := by
    rw [incident_eq _ (shrink_grade (graded v)),excess,spread_exact _ (graded v) n tr,
      yangDeficit,shrink_norm,n,a,L,wt']
    linarith only [ts]
  have score : 972*P₂ (lift v) = 58+27*(1-t)^2 := by
    rw [Attack91.score _ norm p,loaded]
    rw [CPair.weight,DeletionFock16.split_total] at wt
    change Geom16.W (state v) = _ at wt
    rw [wt]
  have below : 972*P₂ (lift v) < 89 := by linarith only [score,ts,tn]
  refine ⟨lift v,norm,p,below,?_⟩
  rw [loaded]
  refine ⟨graded v,n,density v,anti,tr,?_,?_,rfl,score,cost,?_⟩
  · rw [totalCost,cost] at h
    linarith only [ts,h,tl]
  · linarith only [ts,h,tn]
  rw [totalCost,cost] at h
  linarith only [ts,h]

end Orbit89.Counter
#check Orbit89.Counter.chart_w
#print axioms Orbit89.Counter.chart_w
#check Orbit89.Counter.chart_shrink
#print axioms Orbit89.Counter.chart_shrink
#check Orbit89.Counter.chart_a
#print axioms Orbit89.Counter.chart_a
#check Orbit89.Counter.density
#print axioms Orbit89.Counter.density
#check Orbit89.Counter.omitted
#print axioms Orbit89.Counter.omitted
