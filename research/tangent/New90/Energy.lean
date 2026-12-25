import New91.Cut

/-! Two independent orbital dilations. One acts on a distinguished axis
and the other acts equally on axes 8 and 9. -/
noncomputable section
namespace New90
open Fock16 Purity16 Finset DeletionFock16
open New91 (G)
open CPair (occ dil dil_coeff)
set_option maxHeartbeats 3200000

def high : Fin 8 ↪ Orb := ⟨fun i => ⟨i.val, by omega⟩, by
  intro i j h
  exact Fin.ext (congrArg (fun k : Orb => k.val) h)⟩
def low : Fin 2 ↪ Orb := ⟨fun i => ⟨i.val+8, by omega⟩, by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩

theorem split (f : Orb → ℝ) : ∑ i, f i = ∑ i, f (high i) + ∑ i, f (low i) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [← add_assoc]
  rfl

def tail (x : Space) := occ x 8 + occ x 9
def scale (x : Space) (r p : ℝ) :=
  dil (dil (dil x 0 r) 8 (Real.sqrt p)) 9 (Real.sqrt p)

theorem scale_grade (x : Space) (hx : grade 4 x) (r p : ℝ) : grade 4 (scale x r p) :=
  CPair.dil_grade _ (CPair.dil_grade _ (CPair.dil_grade _ hx _ _) _ _) _ _

def M (x : Space) := ∑ i, ∑ j, G x (low i) (low j)
def V (x : Space) := ∑ i, ∑ j, G x (low i) (high j)
def Y (x : Space) := ∑ i, ∑ j, G x (high i) (high j)

theorem symm (x : Space) (i j : Orb) : G x i j = G x j i := by
  unfold G CPair.coeff
  rw [pair_neg10,norm_neg]
theorem flip (x : Space) :
    (∑ i, ∑ j, G x (high i) (low j)) = V x := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm _ _ _

theorem weight (x : Space) : 2*CPair.wt (CPair.coeff x) = M x + 2*V x + Y x := by
  have f (i j : Orb) : ‖CPair.coeff x i j‖^2 = G x i j := symm x j i
  rw [CPair.wt,mul_div_cancel₀ _ (by norm_num),split]
  simp only [f,split,sum_add_distrib]
  rw [flip]
  unfold M V Y
  ring

theorem rows (x : Space) (j : Orb) :
    ‖sq x (axis j)‖^2 = (∑ i, G x j (high i)) + (∑ i, G x j (low i)) := by
  rw [← split (G x j),EuclideanSpace.norm_sq_eq]
  simp only [G,CPair.coeff,sq_apply,create_axis]

theorem low_bound (x : Space) : 2*(M x + V x) ≤ (2*‖x‖^2-tail x)^2 := by
  have a := AxisBalance.deletion_all x low
  simp only [rows,sum_add_distrib,create_axis,CPair.putnorm,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a
  change 2*(V x + M x) ≤ (2*‖x‖^2 - ∑ i, occ x (low i))^2 at a
  rw [Fin.sum_univ_two,add_comm (V x)] at a
  exact a

theorem high_bound (x : Space) (hx : grade 4 x) :
    8*(Y x + V x) ≤ (4*‖x‖^2+tail x)^2 := by
  have a := AxisBalance.deletion_all x high
  simp only [rows,sum_add_distrib,create_axis,CPair.putnorm,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,flip] at a
  have z : ∑ i, occ x i = 4*‖x‖^2 := by
    simpa only [CPair.occ, Nat.cast_ofNat] using trace_take x hx
  rw [split,Fin.sum_univ_two] at z
  change (∑ i, occ x (high i)) + tail x = 4*‖x‖^2 at z
  rw [show 8*‖x‖^2-∑ i, occ x (high i)=4*‖x‖^2+tail x by linarith only [z]] at a
  exact a

theorem dil_G (x : Space) (i j k : Orb) (r : ℝ) : G (dil x i r) j k =
    (if j=i ∨ k=i then 1 else r^2)*G x j k := by
  simp only [G,dil_coeff]
  by_cases a : j=i <;> by_cases b : k=i <;> simp [a,b,mul_pow]

theorem low_ne (i : Fin 2) : low i ≠ 0 := by fin_cases i <;> decide
theorem high_ne (i : Fin 8) : high i ≠ 8 ∧ high i ≠ 9 := by fin_cases i <;> decide

theorem scale_M (x : Space) (r p : ℝ) : M (scale x r p) = r^2 * M x := by
  simp only [M,scale,dil_G,low_ne, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have d (k : Orb) : G x k k = 0 := by
    change ‖DeletionFock16.coeff x k k‖^2 = 0
    simp [coeff_diag]
  have l0 : low 0 = 8 := rfl
  have l1 : low 1 = 9 := rfl
  fin_cases i <;> fin_cases j <;> simp +decide [l0,l1,d]

theorem top_gain (x : Space) (r : ℝ) (rp : 0 < r) (rl : r ≤ 1) (i j : Orb) :
    r^2 * G x i j ≤ G (dil x 0 r) i j := by
  rw [dil_G]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · simpa only [one_pow] using pow_le_pow_left₀ rp.le rl 2
  exact le_rfl

theorem scale_V (x : Space) (r p : ℝ) (rp : 0 < r) (rl : r ≤ 1) (hp : 0 ≤ p) :
    p*r^2*V x ≤ V (scale x r p) := by
  simp only [V,scale,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [dil_G,dil_G,Real.sq_sqrt hp,mul_assoc]
  have c := mul_le_mul_of_nonneg_left (top_gain x r rp rl (low i) (high j)) hp
  fin_cases i <;> norm_num [low,(high_ne j).1,(high_ne j).2] at * <;> exact c

theorem scale_Y (x : Space) (r p : ℝ) (rp : 0 < r) (rl : r ≤ 1) (hp : 0 ≤ p) :
    p^2*r^2*Y x ≤ Y (scale x r p) := by
  simp only [Y,scale,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [dil_G,dil_G,Real.sq_sqrt hp,if_neg (not_or.mpr ⟨(high_ne i).2,(high_ne j).2⟩),
    if_neg (not_or.mpr ⟨(high_ne i).1,(high_ne j).1⟩),←mul_assoc p p,←_root_.sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (top_gain x r rp rl _ _) (sq_nonneg _)

def U (x : Space) (r q : ℝ) :=
  let u := scale x r (2-q)
  (2*‖u‖^2 - tail u)/(2*r)
def Z (x : Space) (t q : ℝ) :=
  let z := scale x t (1/q)
  q*(4*‖z‖^2 + tail z)/(4*t)

theorem low_energy (x : Space) (r q : ℝ) (rp : 0 < r) (rl : r ≤ 1) (hq : q ≤ 2) :
    M x/2 + (1-q/2)*V x ≤ (U x r q)^2 := by
  have b := low_bound (scale x r (2-q))
  rw [scale_M] at b
  unfold U
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith only [b,scale_V x r (2-q) rp rl (sub_nonneg.mpr hq)]

theorem high_energy (x : Space) (hx : grade 4 x) (t q : ℝ)
    (tp : 0 < t) (tl : t ≤ 1) (qp : 0 < q) :
    Y x/2 + (q/2)*V x ≤ (Z x t q)^2 := by
  have b := high_bound _ (scale_grade x hx t (1/q))
  have s := scale_Y x t (1/q) tp tl (by positivity)
  have v := scale_V x t (1/q) tp tl (by positivity)
  field_simp at s v
  unfold Z
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg q),s,mul_le_mul_of_nonneg_left v qp.le]

theorem energy (x : Space) (hx : grade 4 x) (r t q : ℝ)
    (rp : 0 < r) (rl : r ≤ 1) (tp : 0 < t) (tl : t ≤ 1)
    (qp : 0 < q) (hq : q ≤ 2) :
    CPair.wt (CPair.coeff x) ≤ (U x r q)^2 + (Z x t q)^2 := by
  linarith only [weight x,low_energy x r q rp rl hq,high_energy x hx t q tp tl qp]

end New90
#print axioms New90.energy
