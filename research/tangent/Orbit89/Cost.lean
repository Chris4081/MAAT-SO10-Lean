import Orbit89.Base

/- Removing two thirds of the fully occupied sector preserves the two
   projections involving at least one of the first four orbitals. The
   complementary projection changes only through the outermost sector. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut Slices16 Fields16
set_option maxHeartbeats 4800000

theorem shrink_put (x : Space) (i : Fin 4) :
    put (first i) (shrink x) = put (first i) x := by
  ext s : 1
  have pos : 0 < miss first (s.erase (first i)) :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [put_at,put_at,shrink_apply,if_neg pos.ne']

theorem shrink_coeff (x : Space) (i : Fin 4) (j : Fin 10) :
    DeletionFock16.coeff (shrink x) (first i) j = DeletionFock16.coeff x (first i) j := by
  have swap (y : Space) : put (first i) (put j y) = -put j (put (first i) y) := by
    simpa only [create_axis] using skew (axis (first i)) (axis j) y
  rw [DeletionFock16.coeff,DeletionFock16.coeff,shrink_put,pair_put,pair_put (first i),swap,swap x,shrink_put]

theorem shrink_top (x : Space) (hx : grade 4 x) :
    TopMap16.top x = TopMap16.top (shrink x) +
      ((4:ℂ)/3 * amp x) • TopMap16.L (outer x) := by
  have row_same (s : Face4) (h : s.card < 4) : row (shrink x) s = row x s := by
    ext t : 1
    change shrink x (join s t) = x (join s t)
    rw [shrink_apply,missed,if_neg (by omega)]
  have out : outer (shrink x) = outer x := row_same _ (by simp)
  have f : BF16.Frow (shrink x) = BF16.Frow x := by
    funext k
    exact row_same _ (by simp)
  have b : bvec (shrink x) = bvec x := by
    funext i
    ext j : 1
    change (-1:ℂ)^i.val * row (shrink x) {i}ᶜ {j} =
      (-1:ℂ)^i.val * row x {i}ᶜ {j}
    rw [row_same _ (by simp [Finset.card_compl])]
  have a : amp (shrink x) = amp x / 3 := by
    change shrink x (join Finset.univ ∅) = x (join Finset.univ ∅) / 3
    rw [shrink_apply,missed,if_pos (by simp)]
  have c : block (shrink x) 2 = block x 2 := by
    ext s : 1
    change (if miss first s = 2 then shrink x s else 0) =
      if miss first s = 2 then x s else 0
    rw [shrink_apply]
    split_ifs <;> first | rfl | omega
  rw [BF16.top_eq hx, BF16.top_eq (shrink_grade hx),out,f,b,a,c]
  module

theorem shrink_loss (x : Space) (hx : grade 4 x) :
    ‖TopMap16.top x - TopMap16.top (shrink x)‖^2 ≤
      (16/9)*mass first x 0*mass first x 4 := by
  rw [shrink_top x hx,add_sub_cancel_left,norm_smul,norm_mul,mul_pow,mul_pow,
    massA hx,Blocks16.mass_E]
  have z : ‖(4:ℂ)/3‖^2 = (16:ℝ)/9 := by norm_num
  rw [z]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (TopMap16.L_bound (outer x)) 2) (by positivity)

theorem shrink_cost (x : Space) (hx : grade 4 x) (p : Dual89.profile x) :
    5/9 ≤ CPair.wt (CPair.coeff (shrink x)) := by
  obtain ⟨a,_,_,_,e,m,_,y,_⟩ := p
  have pay := shrink_loss x hx
  rw [a,e] at pay
  have m0 : 0 ≤ M x := norm_nonneg _
  have fee : ‖TopMap16.top x - TopMap16.top (shrink x)‖ ≤ (2/5)*M x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) m0)
    rw [mul_pow,m]
    linarith only [pay]
  have tri : M x - M (shrink x) ≤ ‖TopMap16.top x - TopMap16.top (shrink x)‖ :=
    norm_sub_norm_le _ _
  have floor : (3/5)*M x ≤ M (shrink x) := by linarith only [tri,fee]
  have cost := pow_le_pow_left₀ (mul_nonneg (by norm_num) m0) floor 2
  rw [mul_pow,m] at cost
  have keep : Yout (shrink x) = Yout x := by simp only [Yout,yn,shrink_coeff]
  rw [FourCut.split,keep,y]
  linarith only [cost,sq_nonneg (Vout (shrink x))]

end Orbit89
#check Orbit89.shrink_put
#print axioms Orbit89.shrink_put
#check Orbit89.shrink_coeff
#print axioms Orbit89.shrink_coeff
#check Orbit89.shrink_top
#print axioms Orbit89.shrink_top
#check Orbit89.shrink_loss
#print axioms Orbit89.shrink_loss
#check Orbit89.shrink_cost
#print axioms Orbit89.shrink_cost
