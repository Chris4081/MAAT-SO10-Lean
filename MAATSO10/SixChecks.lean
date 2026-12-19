import MAATSO10.FixedShape
import MAATSO10.Fourth

/-! Negative controls. An orthogonal residual with no tangent component
does not by itself identify a best unit approximant. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 1300000

lemma miss_core (a b c d : Axis) (ha : inside a) (hb : inside b) (hc : inside c) :
    (∑ i ∈ ({a,b,c,d} : Finset Axis), wt i) ≠ 240 := by
  by_cases hd : d.val ≥ 8
  · have hh : 256 ≤ wt d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have hu := Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _)
      (show d ∈ ({a,b,c,d} : Finset Axis) by simp)
    omega
  have sm (i : Axis) (h : inside i) : wt i ≤ 8 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val ≤ 3 by unfold inside at h; omega)
  have he : wt d ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show d.val ≤ 7 by omega)
  have step (i : Axis) (s : Finset Axis) :
      ∑ j ∈ insert i s, wt j ≤ wt i + ∑ j ∈ s, wt j := by
    by_cases h : i ∈ s
    · rw [Finset.insert_eq_of_mem h]; omega
    exact (Finset.sum_insert h).le
  have h1 := step a {b,c,d}
  have h2 := step b {c,d}
  have h3 := step c {d}
  rw [Finset.sum_singleton] at h3
  have h4 := sm a ha
  have h5 := sm b hb
  have h6 := sm c hc
  omega

theorem wrong_frame :
    AngularOnly y₀ ∧ y₀ first = 0 ∧ N y₀ = 1 ∧ P y₀ = 0 ∧
    4*P y₀ < 5*N y₀*(2*N y₀-4*(y₀ first)^2) ∧ ¬ Nearest 1 y₀ (X₀ 1) := by
  have hh : AngularOnly y₀ := by
    intro a b c d ha hb hc
    simp [e,pick,y₀,single,integerForm,miss_core a b c d ha hb hc]
  have hz : y₀ first = 0 := by
    simp [y₀,single,integerForm,show (∑ i ∈ first.val, wt i) = 15 by decide]
  have hn : N y₀ = 1 := congrArg Prod.fst vAdata
  have hp : P y₀ = 0 := congrArg (fun q => q.2.2.1) vAdata
  have hf : 4*P y₀ < 5*N y₀*(2*N y₀-4*(y₀ first)^2) := by norm_num [hn,hp,hz]
  exact ⟨hh,hz,hn,hp,hf,fun h => hf.not_ge (sixth h)⟩

end MAAT.Cone

namespace MAAT.Benchmark
set_option maxHeartbeats 1600000

theorem five_insufficient_005 :
    let n : ℝ := 1
    let r : ℝ := 7/25
    let d : ℝ := 24/25
    let p : ℝ := 6/5
    let c : ℝ := -3/2
    0 < r ∧ 0 < d ∧ n = r^2+d^2 ∧ 5*n*d^2 ≤ 4*p ∧ 8*r^2*d^2 ≤ p ∧
    |c| ≤ 3*r*d^2+5.59*d^3 ∧ 7*(max 0 (|c|-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2) ∧
    4*p < 5*n*(2*n-4*r^2) ∧ 3*(n-1)^2+a*p+b*c+0.05*c^2 < 0 := by
  norm_num [a,b,max_def]

end MAAT.Benchmark
