import Affine.Bound
import Global.Balance

/-! Four-axis cuts for actual complex vectors. All witnesses come from a
single field. None of the geometric estimates needs a diagonal marginal. -/
noncomputable section
namespace FourCut
open Fock16 Purity16 DeletionFock16
open scoped InnerProductSpace
set_option maxHeartbeats 4200000

def occupation (x : Space) := ∑ i, CPair.occ x (first i)
def M (x : Space) := ‖TopMap16.top x‖
def Vout (x : Space) := Real.sqrt (vn x)
def Yout (x : Space) := Real.sqrt (yn x)

theorem spent (x : Space) :
    4*‖x‖^2 - occupation x =
      mass first x 1+2*mass first x 2+3*mass first x 3+4*mass first x 4 := by
  rw [← weighted]
  simp [occupation,create_axis,CPair.putnorm,Finset.sum_sub_distrib]

theorem low (x : Space) :
    vn x + 2*yn x ≤ (4*‖x‖^2-occupation x)^2/4 := by
  rw [← split_low,spent,← weighted]
  exact deletion x (axis_orth first)

theorem high_count (x : Space) :
    (∑ i, ∑ j, ‖DeletionFock16.coeff x (last i) (last j)‖^2) = 2*mn x := by
  let f (i j : Fin 6) := if i < j then ‖DeletionFock16.coeff x (last i) (last j)‖^2 else 0
  have h (i j : Fin 6) : ‖DeletionFock16.coeff x (last i) (last j)‖^2 = f i j+f j i := by
    rcases lt_trichotomy i j with p|rfl|p
    · simp [f,p,not_lt.mpr p.le]
    · simp [f,coeff_diag]
    · simp [f,p,not_lt.mpr p.le]
      rw [coeff_skew,norm_neg]
  have r : mn x = ∑ i, ∑ j, f i j := by simp only [mn,f, Finset.sum_filter]
  rw [r,two_mul]
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => f j i)]

theorem high_count_full (x : Space) :
    (∑ i, ‖sq x (axis (last i))‖^2) = vn x + 2*mn x := by
  simp only [EuclideanSpace.norm_sq_eq,split_ten,sq_apply,create_axis,
    Finset.sum_add_distrib]
  rw [← high_count]
  congr 1
  unfold vn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖DeletionFock16.coeff x _ _‖ ^2 = _
  rw [coeff_skew,norm_neg]

theorem high (x : Space) (hx : grade 4 x) :
    6 * (vn x + 2*mn x) ≤ (2*‖x‖^2 + occupation x)^2 := by
  have h := AxisBalance.deletion_all x last
  rw [high_count_full] at h
  have e : (∑ i, ‖create (axis (last i)) x‖^2) = 2*‖x‖^2+occupation x := by
    have t : ∑ i, CPair.occ x i = 4*‖x‖^2 := by
      simpa only [CPair.occ, Nat.cast_ofNat] using trace_take x hx
    rw [split_ten] at t
    simp [occupation,create_axis,CPair.putnorm,Finset.sum_sub_distrib]
    linarith only [t]
  rw [e] at h
  exact_mod_cast h

theorem block_grade (x : Space) (hx : grade 4 x) (k : ℕ) :
    grade 4 (block x k) := by
  intro s ne
  simp [block,hx s ne]

theorem cc_occ (x : Space) :
    occupation (block x 2) = 2 * ‖block x 2‖^2 := by
  have e : ∑ i, ‖create (axis (first i)) (block x 2)‖^2 = 2*‖block x 2‖^2 := by
    rw [weight_trace,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : miss first s = 2 <;> simp [block,h]
  rw [weighted, ← spent] at e
  linarith only [e]

/-- Sharp C-square coefficient, including the zero middle block. -/
theorem cc (x : Space) (hx : grade 4 x) :
    3 * ‖TopMap16.top (block x 2)‖^2 ≤ 4 * (mass first x 2)^2 := by
  have q := high (block x 2) (block_grade x hx 2)
  rw [cc_occ,block_mass] at q
  rw [TopMap16.top_norm]
  linarith only [q,show 0 ≤ vn (block x 2) by unfold vn;positivity]

theorem projection (x : Space) (hx : grade 4 x) :
    3 * (Geom16.K x)^2 ≤ 4 * (mass first x 2)^2 := by
  have est : Geom16.K x ≤ ‖TopMap16.top (block x 2)‖ := by
    unfold Geom16.K BF16.projected TopMap16.K
    rcases (norm_nonneg (TopMap16.top x)).eq_or_lt with h|h
    · rw [← h,div_zero]
      exact norm_nonneg _
    apply (div_le_iff₀ h).mpr
    rw [mul_comm]
    exact norm_inner_le_norm _ _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Geom16.K_nonneg x) est 2)
    (by norm_num : (0:ℝ) ≤ 3)).trans (cc x hx)

theorem nonneg (x : Space) (k : ℕ) : 0 ≤ mass first x k :=
  (block_mass x k) ▸ sq_nonneg _

theorem scalar {a b c d e K Lambda m r z y η : ℝ} (h : High15.Data a b c d e K Lambda m r z y η)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e)
    (cap : 3*K^2 ≤ 4*c^2) :
    12*m^2 ≤ (2*a+3*b+4*c+5*d+6*e)^2 := by
  obtain ⟨U,R,x,P,Q,u,w,p,q,re,uu,ww,pp,_,_,_,pm,qm,tot⟩ := h.cost
  have a0 := h.na
  have d0 := h.nd
  have rt : (Real.sqrt 12)^2 = 12 := Real.sq_sqrt (by norm_num)
  have ap : Real.sqrt 12 * P ≤ 2*a + 6*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    have ae := mul_nonneg a0 (show 0 ≤ e-U by linarith only [re,ww,sq_nonneg w])
    linarith only [pm,ae,sq_nonneg (2*a-6*e)]
  have bq : Real.sqrt 12 * Q ≤ 3*b + 5*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    have dx := mul_nonneg d0 (show 0 ≤ x by linarith only [pp,sq_nonneg p])
    linarith only [qm,dx,sq_nonneg (3*b-5*d),mul_nonneg b0 d0]
  have ck : Real.sqrt 12 * K ≤ 4*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [cap]
  have bound : Real.sqrt 12 * m ≤ 2*a+3*b+4*c+5*d+6*e := by
    linarith only [ap,bq,ck,mul_le_mul_of_nonneg_left tot (Real.sqrt_nonneg 12)]
  have fin := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 12) h.mn) bound 2
  rwa [mul_pow,rt] at fin

theorem m_bound (x : Space) (hx : grade 4 x) :
    12 * (M x)^2 ≤ (6*‖x‖^2 - occupation x)^2 := by
  obtain ⟨_,_,_,d,_⟩ := Geom16.transfer x hx
  have e := scalar d (nonneg x 1) (nonneg x 2) (nonneg x 4) (projection x hx)
  have f : 6*‖x‖^2 - occupation x =
      2*mass first x 0+3*mass first x 1+4*mass first x 2+5*mass first x 3+6*mass first x 4 := by
    linarith only [spent x,total_mass first x]
  rw [f]
  exact e

theorem v_sq (x : Space) : Vout x ^ 2 = vn x :=
  Real.sq_sqrt (by unfold vn;positivity)
theorem y_sq (x : Space) : Yout x ^ 2 = yn x :=
  Real.sq_sqrt (by unfold yn;positivity)

theorem split (x : Space) :
    CPair.wt (CPair.coeff x) = M x ^ 2 + Vout x ^ 2 + Yout x ^ 2 := by
  rw [CPair.weight,split_total,v_sq,y_sq,M,TopMap16.top_norm]

theorem four (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    occupation x ≤ 4 ∧
    4 - occupation x = mass first x 1+2*mass first x 2+3*mass first x 3+4*mass first x 4 ∧
    occupation x = 4*mass first x 0+3*mass first x 1+2*mass first x 2+mass first x 3 ∧
    CPair.wt (CPair.coeff x) = M x ^ 2 + Vout x ^ 2 + Yout x ^ 2 ∧
    Vout x ^ 2 + 2*Yout x ^ 2 ≤ (4 - occupation x)^2/4 ∧
    6 * (Vout x ^ 2 + 2*M x ^ 2) ≤ (2 + occupation x)^2 ∧
    12*M x ^ 2 ≤ (6 - occupation x)^2 := by
  have e := spent x
  rw [unit,mul_one] at e
  refine ⟨?_,e,?_,split x,?_,?_,?_⟩
  · linarith only [e,nonneg x 1, nonneg x 2,nonneg x 3,nonneg x 4]
  · linarith only [e,total_mass first x,unit]
  · rw [v_sq,y_sq];simpa only [unit,mul_one] using low x
  · rw [v_sq,M,TopMap16.top_norm];simpa only [unit,mul_one] using high x hx
  · simpa only [unit,mul_one] using m_bound x hx

end FourCut
#print axioms FourCut.four
