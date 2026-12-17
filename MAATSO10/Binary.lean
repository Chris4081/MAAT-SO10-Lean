import MAATSO10.Values
import MAATSO10.Lines
noncomputable section
namespace MAAT

def QuadF (f : Four → ℝ) : Prop := ∀ x y, ∃ b : ℝ, ∀ s t : ℝ,
  f (s • x + t • y) = s^2*f x+s*t*b+t^2*f y
def QuartF (f : Four → ℝ) : Prop := ∀ x y, ∃ b c d : ℝ, ∀ s t : ℝ,
  f (s • x + t • y) = s^4*f x+s^3*t*b+s^2*t^2*c+s*t^3*d+t^4*f y
variable {f g : Four → ℝ}

theorem QuadF.sum {ι : Type} [Fintype ι] {F : ι → Four → ℝ} (h : ∀ i, QuadF (F i)) :
    QuadF (fun x => ∑ i, F i x) := by
  intro x y
  choose b hb using fun i => h i x y
  refine ⟨∑ i, b i,fun s t => ?_⟩
  simp only [hb,Finset.sum_add_distrib,Finset.mul_sum]

theorem QuadF.div (hf : QuadF f) (r : ℝ) : QuadF (fun x => f x / r) := by
  intro x y
  obtain ⟨b,hb⟩ := hf x y
  exact ⟨b/r,fun s t => by dsimp only; rw [hb]; ring⟩

theorem QuadF.mul (hf : QuadF f) (hg : QuadF g) : QuartF (fun x => f x * g x) := by
  intro x y
  obtain ⟨b,hb⟩ := hf x y
  obtain ⟨c,hc⟩ := hg x y
  refine ⟨f x*c+b*g x,f x*g y+b*c+f y*g x,f y*c+b*g y,fun s t => ?_⟩
  dsimp only; rw [hb,hc]; ring

theorem QuadF.sq (hf : QuadF f) : QuartF (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem QuartF.sum {ι : Type} [Fintype ι] {F : ι → Four → ℝ} (h : ∀ i, QuartF (F i)) :
    QuartF (fun x => ∑ i, F i x) := by
  intro x y
  choose b c d hb using fun i => h i x y
  refine ⟨∑ i, b i,∑ i, c i,∑ i, d i,fun s t => ?_⟩
  simp only [hb,Finset.sum_add_distrib,Finset.mul_sum]

theorem QuartF.scale (r : ℝ) (hf : QuartF f) : QuartF (fun x => r * f x) := by
  intro x y
  obtain ⟨a,b,c,h⟩ := hf x y
  exact ⟨r*a,r*b,r*c,fun s t => by dsimp only; rw [h]; ring⟩

theorem QuartF.div (hf : QuartF f) (r : ℝ) : QuartF (fun x => f x / r) := by
  intro x y
  obtain ⟨a,b,c,h⟩ := hf x y
  exact ⟨a/r,b/r,c/r,fun s t => by dsimp only; rw [h]; ring⟩

theorem QuartF.add (hf : QuartF f) (hg : QuartF g) : QuartF (fun x => f x + g x) := by
  intro x y
  obtain ⟨a,b,c,h⟩ := hf x y
  obtain ⟨a',b',c',h'⟩ := hg x y
  exact ⟨a+a',b+b',c+c',fun s t => by dsimp only; rw [h,h']; ring⟩

theorem QuartF.sub (hf : QuartF f) (hg : QuartF g) : QuartF (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (scale (-1) hg)

theorem quad_entries (i j k l : PairIx) : QuadF (fun x => Q x i j * Q x k l) := by
  intro x y
  refine ⟨Q x i j * Q y k l + Q y i j * Q x k l,fun s t => ?_⟩
  have ha : Q (s • x + t • y) = fun a b => s * Q x a b + t * Q y a b := by
    funext a b
    change op _ a b = _
    rw [op_add,op_scale,op_scale]; rfl
  dsimp only; rw [ha]; ring

theorem quad_gram (i j : PairIx) : QuadF (fun x => gram (Q x) i j) :=
  QuadF.sum fun k => quad_entries i k j k
theorem quad_N : QuadF N := by
  simp only [sqNorm,pow_two,show N = fun x => sqNorm (Q x) / 24 from rfl]
  exact (QuadF.sum fun i => QuadF.sum fun j => quad_entries i j i j).div _
theorem quart_gram : QuartF (fun x => sqNorm (gram (Q x))) :=
  QuartF.sum fun i => QuartF.sum fun j => (quad_gram i j).sq
theorem quart_D : QuartF D := by
  have qt : ∀ i j, QuadF (fun x => T x i j) := by
    intro i j
    simp only [T_partial,partialTr]
    exact (QuadF.sum fun k => quad_gram (i,k) (j,k)).div _
  exact (QuartF.scale 4 quad_N.sq).sub (QuartF.sum fun i => QuartF.sum fun j => (qt i j).sq)
theorem quart_P : QuartF P :=
  (QuartF.scale 6 quad_N.sq).sub (quart_gram.div 16)
theorem quart_Z : QuartF Z4 :=
  (quart_gram.sub (QuartF.scale 2 (QuartF.sum fun i => QuartF.sum fun j =>
    (quad_gram i j).mul (quad_gram (i.1,j.1) (i.2,j.2))))).div 32

theorem derivative_of_four (a b c d e : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => a+t*b+t^2*c+t^3*d+t^4*e) 0 = 2*c := by
  have der : deriv (fun t : ℝ => a+t*b+t^2*c+t^3*d+t^4*e) =
      fun t => b+t*(2*c)+t^2*(3*d)+t^3*(4*e) := by
    ext t
    apply HasDerivAt.deriv
    have u := hasDerivAt_id' t
    convert ((((u.mul_const b).const_add a).add ((u.pow 2).mul_const c)).add
      ((u.pow 3).mul_const d)).add ((u.pow 4).mul_const e) using 1
    norm_num; ring
  rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,der]
  apply HasDerivAt.deriv
  have u := hasDerivAt_id' (0:ℝ)
  convert (((u.mul_const (2*c)).const_add b).add ((u.pow 2).mul_const (3*d))).add
    ((u.pow 3).mul_const (4*e)) using 1
  norm_num
end MAAT
