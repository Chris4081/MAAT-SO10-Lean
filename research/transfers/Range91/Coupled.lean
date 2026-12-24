import Global.Sharper

/-! A two-axis cut retaining both projected row masses. If the
complementary entry vanishes, dilation of either axis scales the other
entire row. This is stronger than bounding the scaled row independently. -/
noncomputable section
namespace Range91
open Fock16 Purity16 Finset CPair
open DeletionFock16 (pair_neg10)
set_option maxHeartbeats 6200000

theorem rem_row (x : Space) (i : Orb) :
    remW x i = ∑ k, ‖CPair.coeff x i k‖^2 := by
  have t := star_energy (show Alt (CPair.coeff (dil x i 0)) from fun k l => pair_neg10 _ _)
    (absent (removed x i))
  rw [dil_W,EuclideanSpace.norm_sq_eq] at t
  change _ = ∑ k, ‖CPair.coeff (dil x i 0) i k‖^2 at t
  simp only [dil_coeff, true_or, if_true] at t
  unfold remW
  linarith only [t]

theorem rem_dilate (x : Space) (i j : Orb) (ne : j ≠ i) (z : CPair.coeff x i j=0)
    (h : ℝ) (hh : -1 ≤ h) :
    remW (after x j h) i = (1+h)*remW x i := by
  rw [rem_row,rem_row,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [after,dil_coeff]
  by_cases e : k=j
  · simp [e,z]
  rw [if_neg (not_or.mpr ⟨ne.symm,e⟩),norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (by linarith only [hh])]

def Two (N W m n p : ℝ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → (1+h)*W ≤
    4*((1+h)*(n-p)+h*(m-p))*(N-m-n+p) + 6*(m+h*p)*(N-m+h*(n-p))

theorem common (x : Space) (hx : grade 4 x) (i j : Orb) (ne : j ≠ i)
    (z : CPair.coeff x i j=0) :
    Two (‖x‖^2) (wt (CPair.coeff x)) (occ x i) (occ x j) (joint x i j) := by
  intro h hh
  have hp : -1 ≤ h := by linarith only [hh]
  obtain ⟨g,n,w,t⟩ := after_all x hx j h hp
  have z' : CPair.coeff x j i=0 := (pair_neg10 _ _).trans (by change -CPair.coeff x i j=0; rw [z,neg_zero])
  have ra := residual x i j ne z
  have rb := residual x j i ne.symm z'
  rw [dil_occ,joint_sym x j i] at ra
  rw [dil_occ] at rb
  have a : wt (CPair.coeff (after x j h)) - remW (after x j h) i ≤
      6 * occ (after x j h) i * (‖after x j h‖^2 - occ (after x j h) i) := by
    rw [remW,sub_sub_cancel]
    exact incident _ g i
  rw [w,rem_dilate x i j ne z h hp,t,dil_occ,n] at a
  linarith only [a,mul_le_mul_of_nonneg_left ra (add_nonneg zero_le_one hh),
    mul_le_mul_of_nonneg_left rb hh]

theorem last_pair (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (diag : Diagonal x) :
    ∃ n p : ℝ, n ≤ occ x 7 ∧ 0 ≤ n ∧ Two 1 (wt (CPair.coeff x)) (occ x 9) n p := by
  have c : Compressed x {7,8} (occ x 7) :=
    compressed_init x hx diag (by intro i hi; apply o; revert i; decide)
  obtain ⟨u,hu,s,z⟩ := flip_zero x 9 7 8 (by decide) (by decide) (by decide)
  have f : u 9=0 := s 9 (by decide) (by decide)
  have v := compressed_flip c hu (fun i h => s i
    (by rintro rfl; simp at h) (by rintro rfl; simp at h))
  have p := compressed_axis v (by decide : (7:Orb) ∈ ({7,8}:Finset Orb))
  have b := common _ (flip_grade u hx) 9 7 (by decide) z
  rw [flip_norm _ hu,unit,keep_occ x _ u hu f,flip_energy _ hu] at b
  exact ⟨_,_,p,sq_nonneg _,b⟩

#print axioms common
#print axioms last_pair
end Range91
