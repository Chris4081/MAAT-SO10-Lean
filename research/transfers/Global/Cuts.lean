import Global.Cap
import Global.Three

/-! Join the three- and four-axis cuts without replacing the state
or its orbital frame. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
set_option maxHeartbeats 4200000

theorem top3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    DoubleStep.Top3 (wt (coeff x)) (occ x 0+occ x 1+occ x 2)
      ((1-occ x 0)^2+(1-occ x 1)^2+(1-occ x 2)^2) := by
  have b := ThreeCut.top3 x hx unit
  simp (disch:=decide) only [ThreeCut.axes,sum_insert,sum_singleton,←add_assoc] at b
  exact b

theorem top4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    DoubleStep.Top4 (wt (coeff x)) (occ x 0+occ x 1+occ x 2+occ x 3)
      ((1-occ x 0)^2+(1-occ x 1)^2+(1-occ x 2)^2+(1-occ x 3)^2) := by
  have b := FourCut.top4 x hx unit
  simp only [FourCut.occupation,FourCut.penalty,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,←add_assoc] at b
  exact b

theorem leading_cut (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (o : Antitone (occ x)) (hi : occ x 0 ≤ 0.7051)
    (lo : 2.586 ≤ occ x 0+occ x 1+occ x 2+occ x 3) : wt (coeff x) < 32/25 := by
  by_contra! h
  have a := o (show (0:Orb) ≤ 1 by decide)
  have b := o (show (1:Orb) ≤ 2 by decide)
  have c := o (show (2:Orb) ≤ 3 by decide)
  have s := DoubleStep.three _ _ _ _ h hi a b (top3 x hx unit)
  exact (not_lt.mpr h) (DoubleStep.finish _ _ _ lo (by linarith only [hi,a,b,c])
    (DoubleStep.four _ _ _ _ hi a b c s.le lo) (top4 x hx unit))

theorem restricted_cap (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (hh : DoubleStep.High (wt (coeff x)) (occ x 0))
    (t3 : DoubleStep.Tail3 (wt (coeff x)) (occ x 9) (occ x 7))
    (t5 : DoubleStep.Tail5 (wt (coeff x)) (occ x 9) (occ x 5)) :
    wt (coeff x) < 32/25 := by
  have l := low x hx unit tr s 9
  rw [ten] at tr s
  exact (DoubleStep.scalar_cap _ _ _ _ _ _ _ _ _ _ _
    ⟨o (by decide),o (by decide),o (by decide),o (by decide),o (by decide),
      o (by decide),o (by decide),o (by decide),o (by decide)⟩
      tr s hh l t3 t5 (top3 x hx unit) (top4 x hx unit)).1

/-- All three remaining conditions refer to one common basis of natural orbitals.
The two cuts, Low, order, and both trace identities are conclusions. -/
theorem natural_cuts (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    let y := load (Cut16.move U x)
    grade 4 y ∧ ‖y‖^2 = 1 ∧ Antitone (occ y) ∧
    (∑ i, occ y i) = 4 ∧ (∑ i, occ y i^2) = 56/27 ∧
    wt (coeff y) = 36*P₂ x-58/27 ∧
    (∀ i j : Orb, i ≠ j → gamma (tensor y) 1 (fun _ => i) (fun _ => j) = 0) ∧
    (occ y 0 ≤ 0.7051 → 2.586 ≤ occ y 0+occ y 1+occ y 2+occ y 3 →
      P₂ x < 1157/12150) ∧
    (DoubleStep.High (wt (coeff y)) (occ y 0) →
      DoubleStep.Tail3 (wt (coeff y)) (occ y 9) (occ y 7) →
      DoubleStep.Tail5 (wt (coeff y)) (occ y 9) (occ y 5) →
      P₂ x < 1157/12150) := by
  obtain ⟨U,hu,hx,n,o,_,tr,s,w,diag⟩ := data x unit
  let y := load (Cut16.move U x)
  have eq : ∑ i, occ y i^2 = 56/27 := by rw [s,p];norm_num
  have id : wt (coeff y) = 36*P₂ x-58/27 := by linarith only [w,p]
  refine ⟨U,hu,hx,n,o,tr,eq,id,diag,fun hi lo => ?_,fun hh t3 t5 => ?_⟩
  · linarith only [leading_cut y hx n o hi lo,id]
  · linarith only [restricted_cap y hx n o tr eq hh t3 t5,id]

#print axioms leading_cut
#print axioms restricted_cap
#print axioms natural_cuts
end CPair
