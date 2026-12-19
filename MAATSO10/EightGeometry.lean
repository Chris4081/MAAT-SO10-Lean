import MAATSO10.SevenGeometry
import MAATSO10.SpectralProducts
import MAATSO10.FixedShape

/-! Eighth constraint. Exclude the second tuple even when z is free. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 2300000

lemma sum_axes (t : Axis → ℝ) :
    (∑ i, t i) = t 0+t 1+t 2+t 3+t 4+t 5+t 6+t 7+t 8+t 9 := by
  rw [show (Finset.univ : Finset Axis) = {0,1,2,3,4,5,6,7,8,9} by decide]
  simp [Finset.sum_insert]
  ring

theorem two_spectral_floors {X : Four} (h : Nearest 1 X (X₀ 1)) :
    (4*(X first)^2 ≤ N X → 11/8*(N X)^2 ≤ D X) ∧
    (10*(X first)^2 ≤ 3*N X → 33/25*(N X)^2 ≤ D X) := by
  obtain ⟨g,hg,t,ht,he⟩ := ordered_axes X
  obtain ⟨s,v⟩ := spectrum_caps h hg he
  obtain ⟨sum,hd⟩ := diagonal_defect he
  have hu := (diagonal_bounds he 0).2
  have hl := (diagonal_bounds he 9).1
  rw [oN _ hg] at hu sum
  rw [oD _ hg,oN _ hg] at hd
  simp only [mul_sub,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul,sum] at hd
  rw [sum_axes] at hd sum
  have chain (i j : Axis) (hij : i ≤ j) : t j ≤ t i := ht hij
  constructor
  · intro hq
    have hh := spectral_quarter (N X) _ _ _ _ _ _ _ _ _ _ sum hu
      (chain 0 1 (by decide)) (chain 1 2 (by decide)) (chain 2 3 (by decide))
      (chain 3 4 (by decide)) (chain 4 5 (by decide)) (chain 5 6 (by decide))
      (chain 6 7 (by decide)) (chain 7 8 (by decide)) (chain 8 9 (by decide))
      hl (by linarith only [hq,s]) (by linarith only [hq,v])
    linarith only [hh,hd]
  · intro hq
    have hh := spectral_three_tenths (N X) _ _ _ _ _ _ _ _ _ _ sum hu
      (chain 0 1 (by decide)) (chain 1 2 (by decide)) (chain 2 3 (by decide))
      (chain 3 4 (by decide)) (chain 4 5 (by decide)) (chain 5 6 (by decide))
      (chain 6 7 (by decide)) (chain 7 8 (by decide)) (chain 8 9 (by decide))
      hl (by linarith only [hq,s]) (by linarith only [hq,v])
    linarith only [hh,hd]

def eighthBound (n p r : ℝ) : Prop :=
  (4*r^2 ≤ n → 55/32*n^2 ≤ p) ∧ (10*r^2 ≤ 3*n → 33/20*n^2 ≤ p)

theorem eighth_nearest {X x : Four} (hx : Nearest 1 X x) :
    eighthBound (N X) (P X) (dot X x) := by
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  have hh : dot X x = changeAxes g X first := by
    unfold dot
    rw [← change_dot g hg X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  rw [hh,← oN g hg X,← oP g hg X]
  obtain ⟨u,v⟩ := two_spectral_floors hc
  have hp := quartic_five_fourths (changeAxes g X)
  exact ⟨fun h => by linarith only [u h,hp],fun h => by linarith only [v h,hp]⟩

theorem eight_geometry (X : Four) :
    ∃ x d, Nearest 1 X x ∧ Seven (N X) (P X) (C X) (dot X x) d (normalZ X x) ∧
      eighthBound (N X) (P X) (dot X x) := by
  obtain ⟨x,d,hx,s⟩ := seven_geometry X
  exact ⟨x,d,hx,s,eighth_nearest hx⟩

theorem excludes_second {X x : Four} (hx : Nearest 1 X x) (hn : N X = 1)
    (hr : dot X x = 9/20) (hp : P X = 17/10) : False := by
  have h := (eighth_nearest hx).1
  rw [hn,hr,hp] at h
  norm_num at h

theorem second_scalar :
    let d := Real.sqrt (319/400)
    Seven 1 (17/10) (-2) (9/20) d (3/4) ∧
    ¬ eighthBound 1 (17/10) (9/20) ∧
    Benchmark.a*(17/10)+Benchmark.b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (319/400)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = 319/400 := Real.sq_sqrt (by norm_num)
  have hm : 0.8 ≤ d := by nlinarith only [hd,hs]
  have hc : |(-2:ℝ)| ≤ 3*(9/20)*d^2+5.59*d^3 := by
    rw [show d^3=d^2*d by ring,hs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hm]
  change Seven 1 (17/10) (-2) (9/20) d (3/4) ∧ _
  refine ⟨⟨⟨?_,hd,?_,?_,?_,hc,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
    norm_num [seventhBound,eighthBound,hs,max_def,Benchmark.a,Benchmark.b]

end MAAT.Cone
