import Orbit89.Weighted
import Global.Standard

/- Quantitative distance of a weighted square to the Yang representative.
   The nonnegative singular strengths can include zero and repetitions. -/
noncomputable section
namespace Orbit89
open Purity16 CPair Finset YangOrbit
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

def leftEdge : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def rightEdge : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]
def pattern (i : Fin 10) : Four :=
  let l : Fin 5 → Orb := ![0,2,4,6,8]
  let r : Fin 5 → Orb := ![1,3,5,7,9]
  ![l (leftEdge i), r (leftEdge i), l (rightEdge i), r (rightEdge i)]

def weightedSquare (d : Fin 5 → ℝ) : Space :=
  make (weighted d) (make (weighted d) vac)

theorem weighted_entries (d : Fin 5 → ℝ) (w : Alt (weighted d))
    (a : Four) (h : StrictMono a) :
    weightedSquare d (supp a) = if supp a ∈ blades then
      2*(d (PairLift.block (a 0)):ℂ)*(d (PairLift.block (a 2)):ℂ) else 0 := by
  have up {i j : Orb} (lt : i < j) : weighted d i j =
      if (i,j) ∈ edges then (d (PairLift.block i):ℂ) else 0 := by
    have f : ∀ i j : Orb, (i,j) ∈ edges → i < j := by decide
    simp [weighted,show (j,i) ∉ edges from fun q => lt_asymm lt (f j i q)]
  have g : ∀ i j k : Orb, i < j → j < k → (i,k) ∉ edges := by decide +kernel
  have q : supp a = {a 0,a 1,a 2,a 3} := by
    rw [supp,show (univ : Finset I) = {0,1,2,3} by decide]
    simp only [image_insert,image_singleton]
  have x := h (show (0:I) < 1 by decide)
  have y := h (show (1:I) < 2 by decide)
  have z := h (show (2:I) < 3 by decide)
  have eq := tensor_square (weighted d) w 1 a
  rw [one_smul,tensor,sorted_orient _ h,one_mul,mul_one,div_mul_eq_mul_div] at eq
  have hn : (Real.sqrt 24 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  have e := (div_left_inj' hn).mp eq
  rw [weightedSquare,e,quad,up x,up z,up (x.trans y),up (x.trans (y.trans z)),
    if_neg (g _ _ _ x y), if_neg (g _ _ _ x (y.trans z)), q]
  simp only [ordered_pairs _ _ _ _ x y z]
  split_ifs <;> first | ring1 | tauto

theorem weighted_off (d : Fin 5 → ℝ) (w : Alt (weighted d))
    (s : Finset Orb) (out : s ∉ blades) : weightedSquare d s = 0 := by
  by_cases h : s.card = 4
  · let b : Blade := ⟨s,h⟩
    have mono : StrictMono (Purity16.labels b) := (s.orderEmbOfFin h).strictMono
    have e := weighted_entries d w _ mono
    rw [supp_labels] at e
    exact e.trans (if_neg out)
  have g := YangOrbit.square_grade (weighted d) 1
  rw [one_smul] at g
  exact g s h

theorem weighted_on (d : Fin 5 → ℝ) (w : Alt (weighted d)) (i : Fin 10) :
    weightedSquare d (PairLift.blade i) =
      ↑(2*d (leftEdge i)*d (rightEdge i)) := by
  have a : ∀ i, ∀ j k, j < k → pattern i j < pattern i k := by decide +kernel
  have b : ∀ i, supp (pattern i) = PairLift.blade i := by decide +kernel
  have c : ∀ i, PairLift.blade i ∈ blades := by decide +kernel
  have l : ∀ i, PairLift.block (pattern i 0) = leftEdge i := by decide +kernel
  have r : ∀ i, PairLift.block (pattern i 2) = rightEdge i := by decide +kernel
  have e := weighted_entries d w (pattern i) (fun _ _ lt => a i _ _ lt)
  rw [b,if_pos (c i),l,r] at e
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using e

theorem weighted_dist (d : Fin 5 → ℝ) (w : Alt (weighted d)) (t : ℝ) :
    ‖weightedSquare d - YangOrbit.representative (t:ℂ)‖^2 =
      ∑ i, (2*d (leftEdge i)*d (rightEdge i) - t)^2 := by
  have spread : univ.image PairLift.blade = blades := by decide +kernel
  have c : ∀ i, PairLift.blade i ∈ blades := by decide +kernel
  have rep (s : Finset Orb) :
      YangOrbit.representative (t:ℂ) s = if s ∈ blades then (t:ℂ) else 0 := rfl
  rw [EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ blades) (by
    intro s _ out
    rw [PiLp.sub_apply,weighted_off d w s out,rep,if_neg out,sub_zero,norm_zero]
    norm_num),← spread,sum_image PairLift.inj.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply,weighted_on d w,rep,if_pos (c i),← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem weighted_deficit (d : Fin 5 → ℝ) (w : Alt (weighted d)) :
    let S := ∑ i, d i ^ 2
    (8/5)*S^2 - ‖weightedSquare d‖^2 = 2*∑ i, (d i^2-S/5)^2 := by
  have zero : YangOrbit.representative 0 = 0 := by ext s : 1; simp [YangOrbit.representative]
  have f := weighted_dist d w 0
  rw [Complex.ofReal_zero,zero,sub_zero] at f
  dsimp only
  rw [f]
  simp [Fin.sum_univ_succ,leftEdge,rightEdge]
  ring

theorem sandwich {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    (a*b-t)^2 ≤ (a^2-t)^2 + (b^2-t)^2 := by
  have step {u v w : ℝ} (p : u ≤ v) (q : v ≤ w) :
      (v-t)^2 ≤ (u-t)^2 + (w-t)^2 := by
    rcases le_total v t with h|h
    · linarith only [sq_nonneg (w-t),pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left p t) 2]
    · linarith only [sq_nonneg (u-t),pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right q t) 2]
  rcases le_total a b with h|h
  · apply step <;> nlinarith
  · rw [add_comm]
    apply step <;> nlinarith

theorem flat (d : Fin 5 → ℝ) (w : Alt (weighted d)) (nd : ∀ i, 0 ≤ d i) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ‖T - YangOrbit.representative (2*S/5:ℂ)‖^2 ≤ 8*((8/5)*S^2 - ‖T‖^2) := by
  let S := ∑ i, d i^2
  change ‖weightedSquare d - YangOrbit.representative (2*(S:ℂ)/5)‖^2 ≤
    8*((8/5)*S^2 - ‖weightedSquare d‖^2)
  rw [show (2*(S:ℂ)/5) = ((2*S/5:ℝ):ℂ) by norm_num,weighted_dist d w]
  have diff : (8/5)*S^2 - ‖weightedSquare d‖^2 =
      2*∑ i, (d i^2-S/5)^2 := weighted_deficit d w
  rw [diff]
  have count (f : Fin 5 → ℝ) :
      (∑ i, 4*(f (leftEdge i) + f (rightEdge i))) = 8*(2*∑ i, f i) := by
    simp [Fin.sum_univ_succ,leftEdge,rightEdge]
    ring
  rw [← count (fun i => (d i^2-S/5)^2)]
  refine sum_le_sum fun i _ => ?_
  linarith only [sandwich (nd (leftEdge i)) (nd (rightEdge i)) (S/5)]

end Orbit89
#check Orbit89.weighted_entries
#print axioms Orbit89.weighted_entries
#check Orbit89.weighted_off
#print axioms Orbit89.weighted_off
#check Orbit89.weighted_on
#print axioms Orbit89.weighted_on
#check Orbit89.weighted_dist
#print axioms Orbit89.weighted_dist
#check Orbit89.weighted_deficit
#print axioms Orbit89.weighted_deficit
#check Orbit89.sandwich
#print axioms Orbit89.sandwich
#check Orbit89.flat
#print axioms Orbit89.flat
