import Global.Choose
import Global.Reflect

/- Eliminate one complementary entry by reflecting in a complex coordinate plane. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open DeletionFock16 (pair pair_create pair_neg10)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem flip_zero (x : Space) (i j k : Orb) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ u : V Orb, ‖u‖=1 ∧ (∀ l, l ≠ j → l ≠ k → u l=0) ∧ coeff (flipU u x) i j=0 := by
  obtain ⟨u,n,s,e⟩ := choose_axis j k jk (coeff x i j) (coeff x i k)
  have f : pair (create u x) (put i x) = u j*coeff x i j + u k*coeff x i k := by
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [← sum_subset (subset_univ ({j,k}:Finset Orb)) (by
      intro l _ hl
      simp only [mem_insert,mem_singleton,not_or] at hl
      rw [s l hl.1 hl.2,zero_mul]),sum_pair jk]
    rfl
  refine ⟨u,n,s,?_⟩
  rw [coeff,flip_put _ n,flip_put _ n,s i ij ik,map_zero,mul_zero,zero_smul,sub_zero,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,flip_pair _ n,
    flip_pair _ n,smul_eq_mul,f]
  unfold coeff at *
  linear_combination -e

theorem flip_keep (x : Space) (u : V Orb) (n : ‖u‖=1) (i j : Orb)
    (a : u i=0) (b : u j=0) : coeff (flipU u x) i j = -coeff x i j := by
  simp only [coeff,flip_put _ n,a,b,map_zero,mul_zero,zero_smul,sub_zero,flip_pair _ n]

theorem flip_row (x : Space) (u : V Orb) (n : ‖u‖=1) (i j k : Orb)
    (a : u i=0) (s : ∀ l, l ≠ j → l ≠ k → u l=0)
    (z : coeff x i j = 0) (z' : coeff x i k = 0) : coeff (flipU u x) i j = 0 := by
  have f : pair (create u x) (put i x) = 0 := by
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    apply sum_eq_zero
    intro l _
    change u l * coeff x i l = 0
    by_cases p : l=j
    · rw [p,z,mul_zero]
    by_cases q : l=k
    · rw [q,z',mul_zero]
    rw [s l p q,zero_mul]
  rw [coeff,flip_put _ n,flip_put _ n,a,map_zero,mul_zero,zero_smul,sub_zero,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,flip_pair _ n,
    flip_pair _ n,smul_eq_mul,f]
  unfold coeff at z
  rw [z,neg_zero,mul_zero,sub_zero]

def after (x : Space) (i : Orb) (h : ℝ) := dil x i (Real.sqrt (1+h))
theorem after_all (x : Space) (hx : grade 4 x) (i : Orb) (h : ℝ) (hh : -1 ≤ h) :
    grade 4 (after x i h) ∧ ‖after x i h‖^2 = ‖x‖^2+h*occ x i ∧
    wt (coeff (after x i h)) = (1+h)*wt (coeff x)-h*remW x i ∧
    ∀ j, occ (after x i h) j = (1+h)*occ x j - h*occ (dil x i 0) j := by
  unfold after
  refine ⟨dil_grade _ hx _ _,?_,?_,?_⟩
  · rw [dil_norm,Real.sq_sqrt (by linarith),add_sub_cancel_left]
  · rw [dil_W,Real.sq_sqrt (by linarith),remW];ring
  · intro j
    rw [dil_occ,dil_occ,Real.sq_sqrt (by linarith)];ring

theorem residual (x : Space) (i j : Orb) (ne : j ≠ i) (z : coeff x i j=0) :
    remW x i ≤ 4*occ (dil x i 0) j*(‖x‖^2-occ x i-occ (dil x i 0) j) := by
  have b := star_inc (removed x i) j
  have a : ∀ k, coeff (dil x i 0) k j = 0 := by
    intro k
    rw [dil_coeff]
    split
    · rename_i h
      rcases h with rfl|hj
      · exact z
      exact (ne hj).elim
    · simp
  have c : inc (dil x i 0) j = wt (coeff (dil x i 0)) := by
    unfold inc wt
    simp only [test]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    have e : coeff (dil x i 0) j l = 0 := by
      exact (pair_neg10 _ _).trans (by rw [show pair (put j (dil x i 0)) (put l (dil x i 0)) = 0
        from a l,neg_zero])
    by_cases o : k=j ∨ l=j
    · rw [if_pos o]
      rcases o with rfl|rfl
      · rw [e]
      · rw [a k]
    rw [if_neg o,Complex.norm_conj]
  rw [c,dil_W,dil_norm] at b
  unfold remW
  linarith only [b]

end CPair
