import Global.Three
import Global.Balance

/-! A variable rescaling of the first three orbital occupations. -/
noncomputable section
namespace New91
open Fock16 Purity16 Finset ThreeCut CPair
open DeletionFock16 (axis pair_formula pair_neg10 create_axis_norm sq_apply create_axis)
set_option maxHeartbeats 1300000

def tri : Fin 3 ↪ Orb := ⟨fun i => ⟨i.val, by omega⟩, by
  intro i j h
  exact Fin.ext (congrArg (fun k : Orb => k.val) h)⟩

theorem tri_sum (f : Orb → ℝ) : ∑ i, f (tri i) = ∑ i ∈ axes, f i := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [axes,Finset.sum_insert (by decide), Finset.sum_insert (by decide),Finset.sum_singleton]
  rfl

def stretch (x : Space) (r : ℝ) : Space :=
  WithLp.toLp 2 fun s => (Real.sqrt (r^(cnt s)/r) : ℂ)*x s

theorem stretch_apply (x : Space) (r : ℝ) (s : Finset Orb) :
    stretch x r s = (Real.sqrt (r^(cnt s)/r) : ℂ)*x s := rfl

theorem tri_cost (x : Space) (r : ℝ) (hr : 0 < r) :
    (∑ i ∈ axes, ‖create (axis i) (stretch x r)‖^2) =
    r*‖band 2 x‖^2 + 2*‖band 1 x‖^2 + 3/r*‖band 0 x‖^2 := by
  have t := occ_count (stretch x r)
  simp only [create_axis,putnorm,sum_sub_distrib,sum_const,nsmul_eq_mul,card3,
    Nat.cast_ofNat,t]
  simp only [EuclideanSpace.norm_sq_eq,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [stretch_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (by positivity : 0 ≤ r^(cnt s)/r),band_apply]
  have b := bound s
  generalize cnt s = k at *
  interval_cases k <;> norm_num <;> field_simp <;> ring

theorem tri_erase (s : Finset Orb) (i : Orb) (hi : i ∈ s) :
    cnt (s.erase i) + (if i ∈ axes then 1 else 0) = cnt s := by
  unfold cnt
  have eq : axes ∩ s.erase i = (axes ∩ s).erase i := by ext j; simp;tauto
  rw [eq]
  by_cases a : i ∈ axes
  · have v := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨a,hi⟩)
    rw [if_pos a]
    exact v
  rw [if_neg a,erase_eq_of_notMem (by simp [a]),add_zero]

theorem tri_total (s : Finset Orb) : cnt s + cnt sᶜ = 3 := by
  have p : axes ∩ s ∪ axes ∩ sᶜ = axes := by
    ext k
    by_cases h : k ∈ s <;> simp [h]
  have d : Disjoint (axes ∩ s) (axes ∩ sᶜ) := by
    simp [disjoint_left];tauto
  rw [cnt,cnt,← card_union_of_disjoint d,p,card3]

theorem stretch_sq (x : Space) (r : ℝ) (hr : 0 < r) (j k : Orb)
    (hj : j ∈ axes) : ‖CPair.coeff (stretch x r) k j‖^2 =
    (if k ∈ axes then 1/r else 1)*‖CPair.coeff x k j‖^2 := by
  let c : ℝ := if k ∈ axes then 1/r else 1
  have hc : 0 ≤ c := by unfold c;split <;> positivity
  have e : CPair.coeff (stretch x r) k j = (Real.sqrt c : ℂ)*CPair.coeff x k j := by
    rw [CPair.coeff,CPair.coeff,pair_formula,pair_formula,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases q : j ∈ s
    · by_cases h : k ∈ sᶜ
      · have d : r^cnt (s.erase j)/r * (r^cnt (sᶜ.erase k)/r) = c := by
          have d1 := tri_erase s j q
          have d2 := tri_erase sᶜ k h
          have d3 := tri_total s
          rw [if_pos hj] at d1
          rw [div_mul_div_comm,← pow_add]
          unfold c
          by_cases b : k ∈ axes
          · rw [if_pos b] at d2
            rw [if_pos b,show cnt (s.erase j)+cnt (sᶜ.erase k) = 1 by omega]
            field_simp
          rw [if_neg b] at d2
          rw [if_neg b,show cnt (s.erase j)+cnt (sᶜ.erase k) = 2 by omega]
          field_simp
        rw [← d,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
        simp only [put_at,if_pos q,if_pos h,stretch_apply]
        ring
      simp only [put_at,if_neg h,mul_zero]
    simp only [put_at,if_neg q,mul_zero,zero_mul]
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc]

theorem three_energy (x : Space) (r : ℝ) (hr : 0 < r) (rr : r ≤ 2) :
    wt (CPair.coeff x) ≤ wt (probe x) +
      (r*‖band 2 x‖^2 + 2*‖band 1 x‖^2 + 3/r*‖band 0 x‖^2)^2/3 := by
  let f (i j : Orb) := if i ∈ axes then ‖CPair.coeff (stretch x r) j i‖^2 else 0
  have h (i j : Orb) : ‖CPair.coeff x i j‖^2 ≤ ‖probe x i j‖^2 + f i j + f j i := by
    have e : ‖CPair.coeff x i j‖ = ‖CPair.coeff x j i‖ := by
      unfold CPair.coeff;rw [pair_neg10,norm_neg]
    by_cases hi : i ∈ axes
    · by_cases hj : j ∈ axes
      · simp only [probe,f,hi,hj,if_true,true_or,stretch_sq x r hr i j hi,
          stretch_sq x r hr j i hj,norm_zero,zero_pow (by decide : 2 ≠ 0),e]
        have d : 1 ≤ 1/r + 1/r := by field_simp;linarith
        linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ‖CPair.coeff x j i‖)]
      simp [probe,f,hi,hj,stretch_sq x r hr i j hi,e]
    by_cases hj : j ∈ axes
    · simp [probe,f,hi,hj,stretch_sq x r hr j i hj]
    simp [probe,f,hi,hj]
  have s := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib] at s
  rw [sum_comm (f:=fun i j => f j i)] at s
  have b : ∑ i, ∑ j, f i j =
      ∑ i ∈ axes, ‖DeletionFock16.sq (stretch x r) (axis i)‖^2 := by
    rw [← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ axes) (by
      intro i _ ne
      by_contra e
      exact ne (by simp [f,e]))]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun i hi => ?_
    simp only [f,hi,if_true, EuclideanSpace.norm_sq_eq,sq_apply,create_axis,CPair.coeff]
  have a := AxisBalance.deletion_all (stretch x r) tri
  rw [tri_sum (fun i => ‖DeletionFock16.sq (stretch x r) (axis i)‖^2),
    tri_sum (fun i => ‖create (axis i) (stretch x r)‖^2),tri_cost _ _ hr, ← b, Nat.cast_ofNat] at a
  unfold wt
  linarith only [s,a]

theorem three (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1) (η : ℝ) (u : 0 < η) (v : η ≤ 2) :
    ∃ a b c e p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
    a+b+c+e=1 ∧ CPair.occ x 0 + CPair.occ x 1 + CPair.occ x 2 = 3*a+2*b+c ∧
    0 ≤ p ∧ 0 ≤ q ∧ p^2 ≤ 4*a*e ∧ 3*q^2 ≤ 16*b*c ∧
    CPair.wt (CPair.coeff x) ≤ (p+q)^2+(η*b+2*c+3/η*e)^2/3 := by
  have z := (totals x).2
  rw [axes,Finset.sum_insert (by decide), Finset.sum_insert (by decide),Finset.sum_singleton,
    ← add_assoc] at z
  refine ⟨‖band 3 x‖^2,‖band 2 x‖^2,‖band 1 x‖^2,‖band 0 x‖^2,
    2*‖band 3 x‖*‖band 0 x‖,2*Real.sqrt (4/3)*‖band 2 x‖*‖band 1 x‖,
    sq_nonneg _,sq_nonneg _,sq_nonneg _,sq_nonneg _,(totals x).1.trans h,z,
    by positivity,by positivity,by exact le_of_eq (by ring),?_,
    (three_energy x η u v).trans (add_le_add (probe_bound x hx) le_rfl)⟩
  apply le_of_eq
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/3)]
  ring

end New91
#print axioms New91.three
