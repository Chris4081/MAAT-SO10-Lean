import Global.Three
import Global.Balance

/-! The three-axis cut with the joint deletion estimate. -/
noncomputable section
namespace CPair
open Fock16 Finset Purity16 ThreeCut
open DeletionFock16 (pair_neg10 axis create_axis sq_apply)
set_option maxHeartbeats 4800000

theorem three_axes (g : Orb → ℝ) : ∑ i ∈ axes, g i = g 0+g 1+g 2 := by
  simp [axes,add_assoc]

theorem three_rows (x : Space) (unit : ‖x‖^2 = 1) :
    ∑ i ∈ axes, ∑ j, ‖CPair.coeff x j i‖^2 ≤
        (3-(occ x 0+occ x 1+occ x 2))^2/3 := by
  let e : Fin 3 ↪ Fin 10 := Fin.castLEEmb (by decide)
  have b := AxisBalance.deletion_all x e
  have q (i : Orb) : ‖DeletionFock16.sq x (axis i)‖^2 =
       ∑ j, ‖CPair.coeff x j i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sq_apply, create_axis]
    rfl
  rw [three_axes]
  simp only [q,create_axis,putnorm,unit,Fin.sum_univ_three,Nat.cast_ofNat] at b
  rw [show e 0 = 0 from rfl,show e 1 = 1 from rfl,show e 2 = 2 from rfl] at b
  linarith only [b]

theorem balanced_penalty (x : Space) (unit : ‖x‖^2 = 1) :
    wt (CPair.coeff x) ≤ wt (probe x) + (3-(occ x 0+occ x 1+occ x 2))^2/3 := by
  let f (i j : Orb) := if i ∈ axes then ‖CPair.coeff x j i‖^2 else 0
  have h (i j : Orb) : ‖CPair.coeff x i j‖^2 ≤ ‖probe x i j‖^2 + f i j + f j i := by
    have e : ‖CPair.coeff x i j‖ = ‖CPair.coeff x j i‖ := by
      unfold CPair.coeff;rw [pair_neg10,norm_neg]
    by_cases hi : i ∈ axes <;> by_cases hj : j ∈ axes <;> simp [probe,f,hi,hj,e]
  have s := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib] at s
  rw [sum_comm (f:=fun i j => f j i)] at s
  have b : ∑ i, ∑ j, f i j ≤ (3-(occ x 0+occ x 1+occ x 2))^2/3 := by
    refine le_trans ?_ (three_rows x unit)
    rw [← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ axes) (by
      intro i _ ne
      by_contra e
      exact ne (by simp [f,e]))]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_le_sum fun i hi => by simp [f,hi]
  unfold wt
  linarith only [s,b]

theorem balanced_top3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    DoubleStep.Top3 (wt (CPair.coeff x)) (occ x 0+occ x 1+occ x 2)
      ((3-(occ x 0+occ x 1+occ x 2))^2/3) := by
  refine ⟨‖band 3 x‖^2,‖band 2 x‖^2,‖band 1 x‖^2,‖band 0 x‖^2,
    2*‖band 3 x‖*‖band 0 x‖,2*Real.sqrt (4/3)*‖band 2 x‖*‖band 1 x‖,
    sq_nonneg _,sq_nonneg _,sq_nonneg _,sq_nonneg _,(totals x).1.trans unit,(by simpa only [three_axes] using (totals x).2),
    by positivity,by positivity,by exact le_of_eq (by ring),?_,
    (balanced_penalty x unit).trans (add_le_add (probe_bound x hx) le_rfl)⟩
  apply le_of_eq
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/3)]
  ring

end CPair
#print axioms CPair.balanced_top3
