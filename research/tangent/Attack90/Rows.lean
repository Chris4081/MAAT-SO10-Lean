import BFProj.Coupled
import Global.Upper
/-! Preserve the minimum of the *same* normalized outer projection in the
occupation tests. No division by a component or by the top norm. -/
noncomputable section
namespace Attack90
open Fock16 Holes16 FourCut Purity16 Finset DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

theorem coord (x : Space) (v : Ext)
    (pr : ∀ Y, ‖⟪TopMap16.top x,TopMap16.L Y⟫_ℂ‖ ≤ M x * ‖⟪v,Y⟫_ℂ‖)
    (i j : Fin 6) (lt : i < j) :
    ‖TopMap16.top x (i,j)‖ ≤ M x * ‖v ({i,j}ᶜ)‖ := by
  let y : Ext := EuclideanSpace.single {i,j}ᶜ 1
  have n : ‖TopMap16.L y (i,j)‖ = 1 := by rw [TopMap16.coord_norm y i j lt];simp [y]
  have zero (p : Fin 6 × Fin 6) (ne : p ≠ (i,j)) : TopMap16.L y p = 0 := by
    rcases p with ⟨k,l⟩
    by_cases h : k < l
    · have diff : ({k,l}ᶜ : Finset (Fin 6)) ≠ {i,j}ᶜ := by
        intro e
        have eq : ({k,l} : Finset (Fin 6)) = {i,j} := by
          simpa using congrArg (fun s => sᶜ) e
        have a : k ∈ ({i,j} : Finset (Fin 6)) := by rw [←eq];simp
        have b : l ∈ ({i,j} : Finset (Fin 6)) := by rw [←eq];simp
        simp at a b
        exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
      apply norm_eq_zero.mp
      rw [TopMap16.coord_norm y k l h]
      simp only [y,EuclideanSpace.single_apply,if_neg diff,norm_zero]
    simp [TopMap16.L_apply,h]
  have b := pr y
  rw [PiLp.inner_apply,sum_eq_single (i,j),RCLike.inner_apply,norm_mul,n,
      RCLike.norm_conj,one_mul] at b
  · simpa only [y,EuclideanSpace.inner_single_right,RCLike.norm_conj,Complex.norm_conj,norm_mul,norm_one,one_mul,mul_one] using b
  · intro p _ h
    rw [zero p h,inner_zero_right]
  · simp

theorem rem_row (x : Space) (i : Orb) :
    CPair.remW x i = ‖DeletionFock16.sq x (axis i)‖^2 := by
  have h : CPair.Alt (CPair.coeff (CPair.dil x i 0)) := fun j k => pair_neg10 _ _
  have a := CPair.star_energy h (CPair.absent (CPair.removed x i))
  rw [CPair.dil_W] at a
  have e : CPair.row (CPair.coeff (CPair.dil x i 0)) i = -DeletionFock16.sq x (axis i) := by
    ext k
    change CPair.coeff (CPair.dil x i 0) i k = -DeletionFock16.sq x (axis i) k
    rw [CPair.dil_coeff,if_pos (Or.inl rfl),sq_apply,create_axis]
    exact pair_neg10 _ _
  rw [e,norm_neg] at a
  unfold CPair.remW
  linarith only [a]

theorem row_axis (x : Space) (v : Ext)
    (pr : ∀ Y, ‖⟪TopMap16.top x,TopMap16.L Y⟫_ℂ‖ ≤ M x * ‖⟪v,Y⟫_ℂ‖)
    (z : ℝ) (k : Fin 6) (cut : ‖lower (axis k) v‖^2 ≤ 1-z) : z*M x^2 ≤ CPair.remW x (last k) := by
  let y := put k (take k v)
  have bd : ‖TopMap16.L y‖^2 ≤ 1-z := by
    have d := cut
    simp [lower,axis,EuclideanSpace.single_apply,ite_smul] at d
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (TopMap16.L_bound y) 2) ?_
    have p := pyth (axis k) (take k v)
    rw [create_axis,show ‖axis k‖=1 by simp [axis],one_pow,one_mul] at p
    unfold y
    linarith only [p,d,sq_nonneg ‖lower (axis k) (take k v)‖]
  let g (j : Fin 6) := ‖DeletionFock16.coeff x (last k) (last j)‖^2
  have single (i j : Fin 6) :
      ‖TopMap16.top x (i,j)‖^2 ≤ (if i=k ∧ i<j then g j else 0) +
        (if j=k ∧ i<j then g i else 0) + M x^2*‖TopMap16.L y (i,j)‖^2 := by
    by_cases h : i < j
    · by_cases a : i=k
      · subst i
        simp [h,Ne.symm h.ne,TopMap16.top,g]
        positivity
      by_cases b : j=k
      · subst j
        simp only [a,false_and,if_false,zero_add,h,and_self,if_true]
        have e : ‖TopMap16.top x (i,k)‖^2 = g i := by
          simp [TopMap16.top,h,g,coeff_skew x (last i) (last k)]
        rw [e]
        exact le_add_of_nonneg_right (by positivity)
      simp only [a,b,false_and,if_false,add_zero,zero_add,TopMap16.coord_norm y i j h]
      have r : y ({i,j}ᶜ) = v ({i,j}ᶜ) := by
        simp [y,put_take_at,Ne.symm a,Ne.symm b]
      rw [r,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coord x v pr i j h) _
    simp [h,TopMap16.top,TopMap16.L_apply]
  have s := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => single i j
  have eq : (∑ i, ∑ j, if i=k ∧ i<j then g j else 0) +
      (∑ i, ∑ j, if j=k ∧ i<j then g i else 0) = ∑ i, g i := by
    rw [sum_comm]
    simp only [ite_and]
    simp only [sum_ite_eq',mem_univ,if_true,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy k i with h|rfl|h
    · simp [h,not_lt.mpr h.le]
    · simp [g,coeff_diag]
    simp [h,not_lt.mpr h.le]
  simp only [sum_add_distrib,←mul_sum] at s
  rw [eq,← Fintype.sum_prod_type (fun p => ‖TopMap16.top x p‖^2),
    ← Fintype.sum_prod_type (fun p => ‖TopMap16.L y p‖^2),←EuclideanSpace.norm_sq_eq (TopMap16.top x),
    ←EuclideanSpace.norm_sq_eq (TopMap16.L y)] at s
  rw [rem_row,EuclideanSpace.norm_sq_eq,split_ten]
  have nn : 0 ≤ ∑ i, ‖DeletionFock16.sq x (axis (last k)) (first i)‖^2 := by positivity
  simp only [sq_apply,create_axis] at nn ⊢
  unfold g M at *
  unfold DeletionFock16.coeff at s
  linarith only [nn,s,mul_le_mul_of_nonneg_left bd (sq_nonneg ‖TopMap16.top x‖)]

theorem row_floor (x : Space) (v : Ext)
    (pr : ∀ Y, ‖⟪TopMap16.top x,TopMap16.L Y⟫_ℂ‖ ≤ M x * ‖⟪v,Y⟫_ℂ‖)
    (z : ℝ) (cut : ∀ u : Out, ‖lower u v‖^2 ≤ (1-z)*‖u‖^2)
    (k : Fin 6) : z*M x^2 ≤ CPair.remW x (last k) := by
  apply row_axis x v pr z k
  simpa [axis] using cut (axis k)

#print axioms row_axis
end Attack90
#print axioms Attack90.coord
#print axioms Attack90.rem_row
#print axioms Attack90.row_floor
