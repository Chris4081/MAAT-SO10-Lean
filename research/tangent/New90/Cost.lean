import New90.Energy

/-! Six local tests, indexed by occupancy of axis zero and the total
occupancy of the last two axes. They control both costs on the same field. -/
noncomputable section
namespace New90
open Fock16 Purity16 Finset
open CPair (occ)
set_option maxHeartbeats 3200000

def flag (i : Orb) (s : Finset Orb) : ℕ := if i ∈ s then 1 else 0
def k (s : Finset Orb) := flag 8 s + flag 9 s

theorem flag_le (i : Orb) (s : Finset Orb) : flag i s ≤ 1 := by unfold flag;split <;> decide

theorem k_le (s : Finset Orb) : k s ≤ 2 := Nat.add_le_add (flag_le 8 s) (flag_le 9 s)

theorem at_axis (x : Space) (i : Orb) :
    occ x i = ∑ s, (flag i s:ℝ)*‖x s‖^2 := by
  rw [CPair.occ_sum]
  exact sum_congr rfl fun s _ => by by_cases h : i ∈ s <;> simp [flag,h]

theorem at_tail (x : Space) :
    tail x = ∑ s, (k s:ℝ)*‖x s‖^2 := by
  simp only [tail,at_axis,k,Nat.cast_add,add_mul,sum_add_distrib]

theorem at_dil (x : Space) (i : Orb) (r : ℝ) (s : Finset Orb) :
    ‖CPair.dil x i r s‖^2 = (r^2)^(flag i s)*‖x s‖^2 := by
  by_cases h : i ∈ s <;> simp [CPair.dil,flag,h,mul_pow]

theorem at_scale (x : Space) (r p : ℝ) (hp : 0 ≤ p) (s : Finset Orb) :
    ‖scale x r p s‖^2 = ((r^2)^(flag 0 s)*p^(k s))*‖x s‖^2 := by
  rw [scale,at_dil,at_dil,at_dil,Real.sq_sqrt hp,k,pow_add]
  ring

def uCost (r q : ℝ) (i j : ℕ) := (2-(j:ℝ))*((r^2)^i*(2-q)^j)/(2*r)
def zCost (t q : ℝ) (i j : ℕ) := q*(4+(j:ℝ))*((t^2)^i*(1/q)^j)/(4*t)

theorem sum_U (x : Space) (r q : ℝ) (hq : q ≤ 2) :
    U x r q = ∑ s, uCost r q (flag 0 s) (k s)*‖x s‖^2 := by
  simp only [U,at_tail,EuclideanSpace.norm_sq_eq,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [at_scale _ _ _ (sub_nonneg.mpr hq),uCost]
  ring

theorem sum_Z (x : Space) (t q : ℝ) (hq : 0 < q) :
    Z x t q = ∑ s, zCost t q (flag 0 s) (k s)*‖x s‖^2 := by
  simp only [Z,at_tail,EuclideanSpace.norm_sq_eq,Finset.mul_sum,←Finset.sum_add_distrib,
    Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [at_scale _ _ _ (by positivity),zCost]
  ring

theorem nonneg (x : Space) (r t q : ℝ) (hr : 0 < r) (ht : 0 < t)
    (qp : 0 < q) (hq : q ≤ 2) : 0 ≤ U x r q ∧ 0 ≤ Z x t q := by
  rw [sum_U x r q hq,sum_Z x t q qp]
  constructor
  · refine sum_nonneg fun s _ => mul_nonneg ?_ (sq_nonneg _)
    have u := sub_nonneg.mpr hq
    have d : 0 ≤ 2-(k s:ℝ) := sub_nonneg.mpr (by exact_mod_cast k_le s)
    unfold uCost
    positivity
  · refine sum_nonneg fun s _ => mul_nonneg ?_ (sq_nonneg _)
    unfold zCost
    positivity

def matchCost (r t q p g a b c : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 2 →
    p*uCost r q i j + g*zCost t q i j ≤ a+b*(i:ℝ)+c*(j:ℝ)

theorem support (x : Space) (h : ‖x‖^2 = 1) (r t q p g a b c : ℝ)
    (qp : 0 < q) (hq : q ≤ 2) (test : matchCost r t q p g a b c) :
    p*U x r q + g*Z x t q ≤ a+b*occ x 0+c*tail x := by
  have one : a+b*occ x 0+c*tail x = a*‖x‖^2+b*occ x 0+c*tail x := by rw [h,mul_one]
  rw [sum_U x r q hq,sum_Z x t q qp,one,at_axis,at_tail,EuclideanSpace.norm_sq_eq]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have e := test (flag 0 s) (k s) (flag_le 0 s) (k_le s)
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg ‖x s‖)]

theorem line (x : Space) (h : ‖x‖^2 = 1) (r t q d T j : ℝ)
    (qp : 0 < q) (hq : q ≤ 2) (peak : occ x 0 ≤ T) (small : j ≤ tail x)
    (fail : tail x ≤ 1.15*occ x 0 - d)
    (p g a b c l D : ℝ) (hp : 0 ≤ b) (hs : 0 ≤ c) (hf : 0 ≤ l)
    (test : matchCost r t q p g a (b-1.15*l) (l-c))
    (ok : a+b*T-c*j-l*d ≤ D) : p*U x r q + g*Z x t q ≤ D := by
  have z := support _ h _ _ _ _ _ _ _ _ qp hq test
  linarith only [z,ok,mul_le_mul_of_nonneg_left peak hp,mul_le_mul_of_nonneg_left small hs,
    mul_le_mul_of_nonneg_left fail hf]

theorem segment (D s u v a b w : ℝ) (h : 0 ≤ u) (ab : a < b) (va : a ≤ v) (vb : v ≤ b)
    (l : u+s*v ≤ D) (p : (D-s*a)^2+a^2 < w) (q : (D-s*b)^2+b^2 < w) :
    u^2 + v^2 < w := by
  have u2 := pow_le_pow_left₀ h (show u ≤ D-s*v by linarith only [l]) 2
  suffices z : (D-s*v)^2+v^2 < w by linarith only [u2,z]
  rcases va.eq_or_lt with av|av
  · rwa [← av]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ab.le)
  linarith only [mul_le_mul_of_nonneg_right p.le (sub_nonneg.mpr vb),
    mul_lt_mul_of_pos_right q (sub_pos.mpr av),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ s^2+1 by positivity))
      (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb))]

end New90
#print axioms New90.support
#print axioms New90.line
#print axioms New90.segment
