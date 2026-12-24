import Affine.Row
import Sectors

/-! Three fixed inner axes. A test supported in the other seven axes
does not mix the four occupation sectors. -/
noncomputable section
namespace ThreeCut
open Fock16 CPair Finset Purity16
open DeletionFock16 (pair pair_put pair_neg10 pair_bound axis pair_formula sq_apply
  create_axis square_estimate)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def axes : Finset Orb := {0,1,2}
def cnt (s : Finset Orb) := (axes ∩ s).card
def band (k : ℕ) (x : Space) : Space :=
  WithLp.toLp 2 fun s => if cnt s = k then x s else 0
def sector (k : ℕ) (x : Space) := ∀ s, cnt s ≠ k → x s = 0
def outside (w : Form) := ∀ i j, i ∈ axes ∨ j ∈ axes → w i j = 0
theorem card3 : axes.card = 3 := by decide
theorem bound (s : Finset Orb) : cnt s ≤ 3 :=
  (card_le_card inter_subset_left).trans card3.le
theorem support (k : ℕ) (x : Space) : sector k (band k x) := by
  intro s ne
  simp [band,ne]
theorem grade_band (k : ℕ) {x : Space} (hx : grade 4 x) :
    grade 4 (band k x) := by
  intro s ne
  simp [band,hx s ne]
theorem band_apply (k : ℕ) (x : Space) (s : Finset Orb) :
    band k x s = if cnt s = k then x s else 0 := rfl
theorem parts (x : Space) : band 3 x + band 2 x + band 1 x + band 0 x = x := by
  ext s : 1
  have b := bound s
  simp only [band_apply,PiLp.add_apply]
  generalize cnt s = k at *
  interval_cases k <;> norm_num

theorem occ_count (x : Space) :
    ∑ i ∈ axes, occ x i = ∑ s, (cnt s:ℝ)*‖x s‖^2 := by
  simp_rw [occ_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]; rfl

theorem occ_sector {k : ℕ} {x : Space} (h : sector k x) :
    ∑ i ∈ axes, occ x i = k*‖x‖^2 := by
  rw [occ_count,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : cnt s = k
  · rw [e]
  simp [h s e]

theorem low_kill {k : ℕ} {x : Space} (h : sector k x) {i : Orb}
    (hi : i ∉ axes) : sector k (take i x) := by
  intro s ne
  have e : axes ∩ insert i s = axes ∩ s := by
    ext j
    by_cases q : j=i <;> simp [q,hi]
  simp [take_at,h _ (show cnt (insert i s) ≠ k by unfold cnt;rw [e];exact ne)]
theorem low_put {k : ℕ} {x : Space} (h : sector k x) {i : Orb}
    (hi : i ∉ axes) : sector k (put i x) := by
  intro s ne
  have e : axes ∩ s.erase i = axes ∩ s := by
    ext j
    by_cases q : j=i <;> simp [q,hi]
  simp [put_at,h _ (show cnt (s.erase i) ≠ k by unfold cnt;rw [e];exact ne)]

theorem kill_sector {w : Form} (hw : outside w) {k : ℕ} {x : Space} (h : sector k x) :
    sector k (kill w x) := by
  intro s ne
  have u (i j : Orb) : conj (w i j) • take j (take i x) s = 0 := by
    by_cases e : i ∈ axes ∨ j ∈ axes
    · simp [hw _ _ e]
    simp [low_kill (low_kill h (not_or.mp e).1) (not_or.mp e).2 s ne]
  simp only [kill,dns,PiLp.smul_apply,eval_sum,u,sum_const_zero,smul_zero]

theorem make_sector {w : Form} (hw : outside w) {k : ℕ} {x : Space} (h : sector k x) :
    sector k (make w x) := by
  intro s ne
  have u (i j : Orb) : w i j • put i (put j x) s = 0 := by
    by_cases e : i ∈ axes ∨ j ∈ axes
    · simp [hw _ _ e]
    simp [low_put (low_put h (not_or.mp e).2) (not_or.mp e).1 s ne]
  simp only [make,ups,map_sum,map_smul,PiLp.smul_apply,eval_sum,u,sum_const_zero,smul_zero]

theorem vanishes {n k : ℕ} {x : Space} (hx : grade n x) (h : sector k x) (e : n < k) :
    x = 0 := by
  ext s : 1
  have b : cnt s ≤ s.card := card_le_card inter_subset_right
  by_cases q : s.card = n
  · exact h s (by omega)
  exact hx s q

theorem one {w : Form} (hw : Alt w) (ho : outside w) {x : Space}
    (hx : grade 4 x) (hs : sector 1 x) :
    ‖make w x‖^2 ≤ 4/3*wt w*‖x‖^2 := by
  let y := kill w x
  have hy : grade 2 y := level2 w hx
  have sy := kill_sector ho hs
  have s := sum_le_univ_sum_of_nonneg (s:=axes) (f:=gap w x 3)
    (fun k => sq_nonneg _)
  have eql : ∑ i ∈ axes, gap w x 3 i = 2*‖y‖^2 := by
    have d (i : Orb) (hi : i ∈ axes) : gap w x 3 i = ‖y‖^2-occ y i := by
      have z (j : Orb) := ho i j (Or.inl hi)
      simp [gap,dns,z,putnorm,y]
    rw [sum_congr rfl d,sum_sub_distrib,sum_const,nsmul_eq_mul,card3,occ_sector sy]
    unfold y;norm_num;ring
  rw [eql,gap_sum _ hx] at s
  norm_num at s
  have b : ‖kill w x‖^2 ≤ wt w * ‖x‖^2 := by
    have a : ‖make w y‖^2 ≤ wt w * ‖y‖^2 := by
      have e := commute_energy hw y
      rw [vanishes (n:=0) (level2 w hy) (kill_sector ho sy) (by decide),norm_zero] at e
      linarith only [e,sum_nonneg (s:=univ) fun k _ => sq_nonneg ‖dn w k y‖]
    change ‖y‖^2 ≤ _
    rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
    · rw [← h];unfold wt;positivity
    have c := norm_inner_le_norm (𝕜:=ℂ) (make w y) x
    rw [dual,show kill w x = y from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,sq_abs] at c
    have d := pow_le_pow_left₀ (sq_nonneg _) c 2
    rw [mul_pow] at d
    apply le_of_mul_le_mul_left _ h
    linarith only [d,mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖)]
  unfold y at s
  linarith only [s,b,commute_energy hw x]

theorem three {w : Form} (hw : Alt w) (ho : outside w) {x : Space}
    (hx : grade 4 x) (hs : sector 3 x) :
    ‖make w x‖^2 ≤ wt w*‖x‖^2 := by
  have e := commute_energy hw x
  rw [vanishes (n:=2) (level2 w hx) (kill_sector ho hs) (by decide),norm_zero] at e
  linarith only [e,sum_nonneg (s:=univ) fun k _ => sq_nonneg ‖dn w k x‖]


theorem totals (x : Space) :
    ‖band 3 x‖^2 + ‖band 2 x‖^2 + ‖band 1 x‖^2 + ‖band 0 x‖^2 = ‖x‖^2 ∧
    ∑ i ∈ axes, occ x i = 3*‖band 3 x‖^2 + 2*‖band 2 x‖^2 + ‖band 1 x‖^2 := by
  rw [occ_count]
  simp only [EuclideanSpace.norm_sq_eq,Finset.mul_sum,← sum_add_distrib,band_apply]
  constructor <;> refine sum_congr rfl fun s _ => ?_
  all_goals
    have b := bound s
    generalize cnt s = k at *
    interval_cases k <;> norm_num

def probe (x : Space) : Form := fun i j =>
  if i ∈ axes ∨ j ∈ axes then 0 else conj (CPair.coeff x i j)

theorem alt (x : Space) : Alt (probe x) := by
  intro i j
  unfold probe CPair.coeff
  rw [pair_neg10 (put j x) (put i x)]
  by_cases a : i ∈ axes <;> by_cases b : j ∈ axes <;> simp [a,b]
theorem outer (x : Space) : outside (probe x) := by
  intro i j e
  simp [probe,e]

theorem value (x : Space) :
    pair (make (probe x) x) x = (wt (probe x) : ℂ) := by
  simp only [make,ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,wt,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : j ∈ axes ∨ k ∈ axes
  · simp [probe,h]
  rw [probe,if_neg h,pair_put,Complex.norm_conj,Complex.sq_norm,← Complex.mul_conj]
  unfold CPair.coeff;ring

theorem flip (w : Form) (x y : Space) :
    pair (make w x) y = pair (make w y) x := by
  have e (i j : Orb) : pair (put i (put j x)) y = pair (put i (put j y)) x := by
    rw [pair_put,pair_neg10,← pair_put j,pc j i,map_neg,LinearMap.neg_apply,neg_neg]
  simp only [make,ups,map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,e]

theorem orth {w : Form} (ho : outside w) (x : Space) (i j : ℕ) (ne : i+j ≠ 3) :
    pair (make w (band i x)) (band j x) = 0 := by
  rw [pair_formula]
  apply sum_eq_zero
  intro s _
  have e : cnt s + cnt sᶜ = 3 := by
    have p : axes ∩ s ∪ axes ∩ sᶜ = axes := by
      ext k
      by_cases h : k ∈ s <;> simp [h]
    have d : Disjoint (axes ∩ s) (axes ∩ sᶜ) := by
      simp [disjoint_left];tauto
    rw [cnt,cnt,← card_union_of_disjoint d,p,card3]
  by_cases q : cnt s = i
  · rw [support j x _ (show cnt sᶜ ≠ j by omega),mul_zero]
  rw [make_sector ho (support i x) s q,mul_zero,zero_mul]

theorem expand (w : Form) (ho : outside w) (x : Space) :
    pair (make w x) x =
      2*pair (make w (band 3 x)) (band 0 x) +
      2*pair (make w (band 1 x)) (band 2 x) := by
  have add (a b : Space) : make w (a+b) = make w a + make w b := by
    simp [make,sum_add_distrib,smul_add]
  conv_lhs => rw [← parts x]
  simp only [add,map_add,LinearMap.add_apply]
  rw [orth ho x 3 3 (by decide),
    orth ho x 3 2 (by decide),
    orth ho x 3 1 (by decide),
    orth ho x 2 3 (by decide),
    orth ho x 2 2 (by decide),
    orth ho x 2 0 (by decide),
    orth ho x 1 3 (by decide),
    orth ho x 1 1 (by decide),
    orth ho x 1 0 (by decide),
    orth ho x 0 2 (by decide),
    orth ho x 0 1 (by decide),
    orth ho x 0 0 (by decide)]
  rw [flip w (band 0 x),flip w (band 2 x)]
  ring


theorem row_upper (x : Space) (unit : ‖x‖^2 = 1) (i : Orb) :
    ∑ j, ‖CPair.coeff x j i‖^2 ≤ (1-occ x i)^2 := by
  have b := pow_le_pow_left₀ (norm_nonneg _) (square_estimate x (axis i) (by simp [axis])) 2
  rw [EuclideanSpace.norm_sq_eq,create_axis,putnorm,unit] at b
  simp only [sq_apply,create_axis] at b
  exact b

theorem penalty (x : Space) (unit : ‖x‖^2 = 1) :
    wt (CPair.coeff x) ≤ wt (probe x) + ∑ i ∈ axes, (1-occ x i)^2 := by
  let f (i j : Orb) := if i ∈ axes then ‖CPair.coeff x j i‖^2 else 0
  have h (i j : Orb) : ‖CPair.coeff x i j‖^2 ≤ ‖probe x i j‖^2 + f i j + f j i := by
    have e : ‖CPair.coeff x i j‖ = ‖CPair.coeff x j i‖ := by
      unfold CPair.coeff;rw [pair_neg10,norm_neg]
    by_cases hi : i ∈ axes <;> by_cases hj : j ∈ axes <;> simp [probe,f,hi,hj,e]
  have s := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib] at s
  rw [sum_comm (f:=fun i j => f j i)] at s
  have b : ∑ i, ∑ j, f i j ≤ ∑ i ∈ axes, (1-occ x i)^2 := by
    rw [← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ axes) (by
      intro i _ ne
      by_contra e
      exact ne (by simp [f,e]))]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_le_sum fun i hi => by simpa [f,hi] using row_upper x unit i
  unfold wt
  linarith only [s,b]

theorem probe_bound (x : Space) (hx : grade 4 x) :
    wt (probe x) ≤ (2*‖band 3 x‖*‖band 0 x‖ +
      2*Real.sqrt (4/3)*‖band 2 x‖*‖band 1 x‖)^2 := by
  let w := probe x
  have wp : 0 ≤ wt w := by unfold wt; positivity
  have u := three (alt x) (outer x) (grade_band 3 hx) (support 3 x)
  have v := one (alt x) (outer x) (grade_band 1 hx) (support 1 x)
  have a : ‖make w (band 3 x)‖ ≤ Real.sqrt (wt w)*‖band 3 x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt wp]
    exact u
  have b : ‖make w (band 1 x)‖ ≤ Real.sqrt (wt w)*Real.sqrt (4/3)*‖band 1 x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt wp,Real.sq_sqrt (by norm_num),mul_comm (wt w)]
    exact v
  have d := norm_add_le (2*pair (make w (band 3 x)) (band 0 x))
    (2*pair (make w (band 1 x)) (band 2 x))
  rw [← expand w (outer x),value,norm_mul,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg wp] at d
  have p := (pair_bound (make w (band 3 x)) (band 0 x)).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  have q := (pair_bound (make w (band 1 x)) (band 2 x)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  change wt w ≤ _
  rcases wp.eq_or_lt with z|pos
  · rw [← z];exact sq_nonneg _
  rw [←Real.sq_sqrt wp]
  apply pow_le_pow_left₀ (by positivity)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr pos)
  rw [←sq,Real.sq_sqrt wp]
  linarith only [p,q,d]

theorem top3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    DoubleStep.Top3 (wt (CPair.coeff x)) (∑ i ∈ axes, occ x i)
      (∑ i ∈ axes, (1-occ x i)^2) := by
  refine ⟨‖band 3 x‖^2,‖band 2 x‖^2,‖band 1 x‖^2,‖band 0 x‖^2,
    2*‖band 3 x‖*‖band 0 x‖,2*Real.sqrt (4/3)*‖band 2 x‖*‖band 1 x‖,
    sq_nonneg _,sq_nonneg _,sq_nonneg _,sq_nonneg _,(totals x).1.trans unit,(totals x).2,
    by positivity,by positivity,by exact le_of_eq (by ring),?_,
    (penalty x unit).trans (add_le_add (probe_bound x hx) le_rfl)⟩
  apply le_of_eq
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/3)]
  ring

end ThreeCut
#print axioms ThreeCut.top3
