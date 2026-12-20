import Mathlib
noncomputable section
namespace PairBox
open scoped NNReal
abbrev X := Fin 19 → ℝ
def mon : List (Fin 19) → X → ℝ
  | [],_ => 1
  | i::s,x => x i*mon s x
def Good (f : X → ℝ) (k : ℕ) : Prop :=
  (∀ x, ‖x‖ ≤ 1 → |f x| ≤ k) ∧
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |f x-f y| ≤ k*‖x-y‖
lemma unitMon (s : List (Fin 19)) (x : X) (hx : ‖x‖ ≤ 1) : |mon s x| ≤ 1 := by
  induction s with
  | nil => simp [mon]
  | cons i s ih =>
    rw [mon,abs_mul]
    exact mul_le_one₀ (by simpa using (norm_le_pi_norm x i).trans hx) (abs_nonneg _) ih
lemma monGood (s : List (Fin 19)) : Good (mon s) (1+s.length) := by
  constructor
  · intro x hx
    exact (unitMon s x hx).trans (by push_cast; simp)
  intro x y hx hy
  induction s with
  | nil => simp [mon]
  | cons i s ih =>
    have a : |x i-y i| ≤ ‖x-y‖ := by simpa using norm_le_pi_norm (x-y) i
    have b : |y i| ≤ 1 := by simpa using (norm_le_pi_norm y i).trans hy
    rw [mon,mon,show x i * mon s x - y i * mon s y =
       (x i-y i)*mon s x + y i*(mon s x-mon s y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h := mul_le_mul a (unitMon s x hx) (abs_nonneg _) (norm_nonneg _)
    have k := mul_le_mul b ih (abs_nonneg _) (by positivity)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith only [h,k]
lemma goodSum {f g : X → ℝ} {a b : ℕ} (c : ℤ) (hf : Good f a) (hg : Good g b) :
    Good (fun x => c*f x+g x) (c.natAbs*a+b) := by
  constructor
  · intro x hx
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    push_cast
    rw [Int.cast_natAbs, Int.cast_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 x hx) (abs_nonneg _)) (hg.1 x hx)
  intro x y hx hy
  rw [show (c:ℝ)*f x+g x-((c:ℝ)*f y+g y)=c*(f x-f y)+(g x-g y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  push_cast
  rw [add_mul,mul_assoc]
  rw [Int.cast_natAbs, Int.cast_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf.2 x y hx hy) (abs_nonneg _)) (hg.2 x y hx hy)
abbrev Poly := List (ℤ × List (Fin 19))
abbrev Row := List (ℤ × Poly)
def evalP : Poly → X → ℝ
  | [],_ => 0
  | (a,s)::p,x => a*mon s x+evalP p x
def sizeP : Poly → ℕ
  | [] => 0
  | (a,s)::p => a.natAbs*(1+s.length)+sizeP p
def evalR : Row → X → ℝ
  | [],_ => 0
  | (a,p)::q,x => a*evalP p x+evalR q x
def sizeR : Row → ℕ
  | [] => 0
  | (a,p)::q => a.natAbs*sizeP p+sizeR q
lemma polyGood (p : Poly) : Good (evalP p) (sizeP p) := by
  induction p with
  | nil => simp [Good,evalP,sizeP]
  | cons item rest ih =>
    obtain ⟨a,s⟩ := item
    exact goodSum a (monGood s) ih
lemma rowGood (q : Row) : Good (evalR q) (sizeR q) := by
  induction q with
  | nil => simp [Good,evalR,sizeR]
  | cons item rest ih =>
    obtain ⟨a,p⟩ := item
    exact goodSum a (polyGood p) ih
def step (R : Fin 19 → Row) (d : ℕ) (x : X) : X := fun i => evalR (R i) x/d
theorem solve (R : Fin 19 → Row) (d : ℕ) (hd : 0<d)
    (test : ∀ i, 2*sizeR (R i) < d) :
    ∃! x : X, ‖x‖ ≤ 1 ∧ ∀ i, d*x i = evalR (R i) x := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  have bound (i : Fin 19) : (sizeR (R i):ℝ) ≤ d/2 := by
    have a : (2:ℝ)*sizeR (R i)<d := by exact_mod_cast test i
    linarith
  let f := step R d
  let B := Metric.closedBall (0:X) 1
  have mem (x : X) : x ∈ B ↔ ‖x‖ ≤ 1 := by simp [B,Metric.mem_closedBall]
  have maps : Set.MapsTo f B B := by
    intro x hx
    apply (mem _).mpr
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simp only [f,step,Real.norm_eq_abs,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    exact ((rowGood _).1 x ((mem x).mp hx)).trans ((bound i).trans (by linarith))
  have lip (x y : X) (hx : x ∈ B) (hy : y ∈ B) : ‖f x-f y‖ ≤ 1/2*‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1:ℝ)/2*‖x-y‖)).mpr
    intro i
    simp only [f,step,Pi.sub_apply,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    apply ((rowGood (R i)).2 x y ((mem x).mp hx) ((mem y).mp hy)).trans
    exact (mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _)).trans (by exact le_of_eq (by ring))
  have hc : ContractingWith (1/2:ℝ≥0) (maps.restrict f B B) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (f x) (f y) ≤ _ * dist (x:X) (y:X)
    simpa [dist_eq_norm] using lip x y x.property y.property
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    maps hc ((mem 0).mpr (by simp)) (edist_ne_top _ _)
  have eq (z : X) : f z = z ↔ ∀ i, d*z i=evalR (R i) z := by
    rw [funext_iff]
    simp only [f,step,div_eq_iff pos.ne']
    constructor <;> intro h i <;> linarith only [h i]
  refine ⟨x,⟨(mem x).mp hx,(eq x).mp hf⟩,?_⟩
  rintro y ⟨hy,h⟩
  have a := lip y x ((mem y).mpr hy) hx
  rw [(eq y).mpr h,show f x=x from hf] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))
end PairBox
#print axioms PairBox.solve
