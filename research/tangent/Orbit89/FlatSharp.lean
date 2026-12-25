import Orbit89.Flat

/- The sharp constant for the weighted square distance. Using triples of
   nonnegative singular strengths removes one unit from the edgewise 8. -/
noncomputable section
namespace Orbit89
open Purity16 CPair Finset YangOrbit
set_option maxHeartbeats 13000000

def edgeGap (a b c : ℝ) := (a-b)^2*(3*(a^2+b^2)+8*a*b-3*c^2)
def triGap (a b c : ℝ) := edgeGap a b c + edgeGap b c a + edgeGap c a b

theorem tri_ordered (a b c : ℝ) (ab : b ≤ a) (bc : c ≤ b) (hc : 0 ≤ c) :
    0 ≤ triGap a b c := by
  let x := a-b
  let y := b-c
  have hx : 0 ≤ x := sub_nonneg.mpr ab
  have hy : 0 ≤ y := sub_nonneg.mpr bc
  have e : triGap a b c =
      6*x^4 + 26*x^3*y + 28*x^3*c + 26*x^2*y^2 + 64*x^2*y*c +
      22*x^2*c^2 + 24*x*y^2*c + 22*x*y*c^2 + 16*y^3*c + 22*y^2*c^2 := by
    unfold triGap edgeGap x y
    ring
  rw [e]
  positivity

theorem tri_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ triGap a b c := by
  have swap (x y z : ℝ) : triGap x y z = triGap y x z := by unfold triGap edgeGap; ring
  have rot (x y z : ℝ) : triGap x y z = triGap y z x := by unfold triGap;ring
  rcases le_total b a with ab|ba
  · rcases le_total c b with bc|cb
    · exact tri_ordered a b c ab bc hc
    rcases le_total c a with ac|ca
    · rw [swap,rot]
      exact tri_ordered a c b ac cb hb
    rw [rot,rot]
    exact tri_ordered c a b ca ab hb
  rcases le_total c a with ac|ca
  · rw [swap]
    exact tri_ordered b a c ba ac hc
  rcases le_total c b with bc|cb
  · rw [rot]
    exact tri_ordered b c a bc ca ha
  rw [rot,swap]
  exact tri_ordered c b a cb ba ha

theorem flat_sharp (d : Fin 5 → ℝ) (w : Alt (weighted d)) (nd : ∀ i, 0 ≤ d i) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ‖T - YangOrbit.representative (2*S/5:ℂ)‖^2 ≤ 7*((8/5)*S^2 - ‖T‖^2) := by
  let S := ∑ i, d i^2
  change ‖weightedSquare d - YangOrbit.representative (2*(S:ℂ)/5)‖^2 ≤
    7*((8/5)*S^2 - ‖weightedSquare d‖^2)
  rw [show (2*(S:ℂ)/5) = ((2*S/5:ℝ):ℂ) by norm_num,weighted_dist d w]
  have diff : (8/5)*S^2 - ‖weightedSquare d‖^2 =
      2*∑ i, (d i^2-S/5)^2 := weighted_deficit d w
  rw [diff,← sub_nonneg]
  let g := fun (i j k : Fin 5) => triGap (d i) (d j) (d k)
  have f (i j k : Fin 5) : 0 ≤ g i j k := tri_nonneg _ _ _ (nd i) (nd j) (nd k)
  let t := g 0 1 2 + g 0 1 3 + g 0 1 4 + g 0 2 3 + g 0 2 4 +
    g 0 3 4 + g 1 2 3 + g 1 2 4 + g 1 3 4 + g 2 3 4
  have tn : 0 ≤ (4/15)*t := by
    unfold t
    linarith only [f 0 1 2,f 0 1 3,f 0 1 4,f 0 2 3,f 0 2 4,
      f 0 3 4,f 1 2 3,f 1 2 4,f 1 3 4,f 2 3 4]
  apply tn.trans_eq
  simp [t,g,triGap,edgeGap,S,Fin.sum_univ_succ,leftEdge,rightEdge]
  ring

theorem flat_optimal (C : ℝ)
    (bound : ∀ d : Fin 5 → ℝ, CPair.Alt (weighted d) → (∀ i, 0 ≤ d i) →
      let S := ∑ i, d i^2
      ‖weightedSquare d - YangOrbit.representative (2*S/5:ℂ)‖^2 ≤
        C*((8/5)*S^2 - ‖weightedSquare d‖^2)) :
    7 ≤ C := by
  let d : Fin 5 → ℝ := ![1,1,1,1,0]
  have w : Alt (weighted d) := by
    have a : ∀ i j : Orb, (i,j) ∈ edges → i < j := by decide
    intro i j
    unfold weighted
    split_ifs <;> first | ring1 | exact False.elim (lt_asymm (a i j (by assumption)) (a j i (by assumption)))
  have nd : ∀ i, 0 ≤ d i := by intro i; fin_cases i <;> norm_num [d]
  have p := bound d w nd
  let S := ∑ i, d i^2
  change ‖weightedSquare d - YangOrbit.representative (2*(S:ℂ)/5)‖^2 ≤
    C*((8/5)*S^2 - ‖weightedSquare d‖^2) at p
  have diff : (8/5)*S^2 - ‖weightedSquare d‖^2 =
      2*∑ i, (d i^2-S/5)^2 := weighted_deficit d w
  rw [show (2*(S:ℂ)/5) = ((2*S/5:ℝ):ℂ) by norm_num,weighted_dist d w,diff] at p
  have h2 : d 2 = 1 := rfl
  have h3 : d 3 = 1 := rfl
  have h4 : d 4 = 0 := rfl
  simp [S,Fin.sum_univ_succ,leftEdge,rightEdge] at p
  norm_num [h2,h3,h4,d] at p
  linarith only [p]

end Orbit89
#check Orbit89.tri_ordered
#print axioms Orbit89.tri_ordered
#check Orbit89.tri_nonneg
#print axioms Orbit89.tri_nonneg
#check Orbit89.flat_sharp
#print axioms Orbit89.flat_sharp
#check Orbit89.flat_optimal
#print axioms Orbit89.flat_optimal
