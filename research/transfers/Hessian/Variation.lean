import Hessian.Projector
import FermionGeometry.Paper16

/-! Full real-line second variations of the homogeneous objective in Paper III.
States and directions have 210 independent complex entries. The trace uses
the same partial marginal as Paper16, without renormalizing the varied field. -/
noncomputable section
namespace FieldHessian
open Filter Purity16 MovingTrace Matrix
open scoped Topology ComplexConjugate
set_option maxHeartbeats 3200000

/-- A local derivative representative and its derivative at the origin. -/
def Second (f : ℝ → ℝ) (b : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt f (g r) r) ∧ HasDerivAt g b 0

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Second.at_zero (hf : Second f a) : HasDerivAt (deriv f) a 0 := by
  obtain ⟨_,h,k⟩ := hf
  exact k.congr_of_eventuallyEq (h.mono fun _ hr => hr.deriv)

theorem Second.sub (hf : Second f a) (hg : Second g b) :
    Second (fun r => f r - g r) (a-b) := by
  obtain ⟨v,hv,dv⟩ := hf
  obtain ⟨w,hw,dw⟩ := hg
  exact ⟨fun r => v r - w r, (hv.and hw).mono fun _ h => h.1.sub h.2, dv.sub dw⟩

theorem Second.scale (k : ℝ) (hf : Second f a) :
    Second (fun r => k * f r) (k*a) := by
  obtain ⟨v,hv,dv⟩ := hf
  exact ⟨fun r => k*v r, hv.mono fun _ h => h.const_mul k, dv.const_mul k⟩

theorem Second.sum {ι : Type} [Fintype ι] (F : ℝ → ι → ℝ) (B : ι → ℝ)
    (h : ∀ i, Second (fun r => F r i) (B i)) :
    Second (fun r => ∑ i, F r i) (∑ i, B i) := by
  unfold Second at h
  choose v hv dv using h
  refine ⟨fun r => ∑ i, v i r, ?_, HasDerivAt.fun_sum fun i _ => dv i⟩
  filter_upwards [Filter.eventually_all.mpr hv] with r hr
  exact HasDerivAt.fun_sum fun i _ => hr i

theorem norm_poly (x z y : ℂ) :
    Second (fun r : ℝ => ‖x + (r:ℂ)*z + (r:ℂ)^2*y‖^2)
      (2*‖z‖^2 + 4*(conj x*y).re) := by
  have real (u v w s : ℝ) : HasDerivAt (fun r => u + r*v + r^2*w) (v+2*s*w) s := by
    have d := hasDerivAt_id' s
    simpa [Pi.pow_def] using (((d.mul_const v).const_add u).add ((d.pow 2).mul_const w))
  have vel (v w s : ℝ) : HasDerivAt (fun r => v+2*r*w) (2*w) s := by
    simpa using (((hasDerivAt_id' s).const_mul 2).mul_const w).const_add v
  let p (u v w r : ℝ) := u+r*v+r^2*w
  let q (v w r : ℝ) := v+2*r*w
  let c (u v w r : ℝ) := 2*p u v w r*q v w r
  have d (u v w : ℝ) : HasDerivAt (c u v w) (2*v^2+4*u*w) 0 := by
    have m := ((real u v w 0).const_mul 2).mul (vel v w 0)
    convert m using 1
    ring
  refine ⟨fun r => c x.re z.re y.re r + c x.im z.im y.im r, Eventually.of_forall ?_, ?_⟩
  · intro r
    have m := ((real x.re z.re y.re r).pow 2).add ((real x.im z.im y.im r).pow 2)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    simpa [Pi.pow_def,Pi.add_def, c,p,q,sq] using m
  · convert (d x.re z.re y.re).add (d x.im z.im y.im) using 1
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring

abbrev X := Paper16.Input
abbrev A := First 1
def line (x y : X) (r : ℝ) : X := fun k => x k + (r:ℂ) * y k
def tensorX (x : X) := tensor (load x)
def N (x : X) := ∑ i, ‖x i‖^2
def T (x : X) : Mat A := (4:ℂ) • gamma (tensorX x) 1
def S (x : X) := (T x * T x).trace.re
def L (P : Mat A) (x : X) := (P * T x).trace.re
def W (x : X) := Geom16.W (load x)

theorem secondN (x y : X) : Second (fun r => N (line x y r)) (2*N y) := by
  unfold N
  rw [Finset.mul_sum]
  apply Second.sum
  intro i
  simpa [line] using norm_poly (x i) (y i) 0

theorem tensor_line (x y : X) (r : ℝ) (i : Four) :
    tensorX (line x y r) i = tensorX x i + (r:ℂ) * tensorX y i := by
  by_cases h : (supp i).card = 4 <;> simp [tensorX,tensor,load,line,h]
  ring

def Z (x y : X) : Mat A := Matrix.of fun i j =>
  4 * ∑ k, (amp (tensorX x) 1 i k * conj (amp (tensorX y) 1 j k) +
             amp (tensorX y) 1 i k * conj (amp (tensorX x) 1 j k))

theorem Zhermitian (x y : X) (i j : A) : Z x y j i = conj (Z x y i j) := by
  simp only [Z, Matrix.of_apply, map_mul, map_sum, map_ofNat, map_add, starRingEnd_self_apply]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem T_line (x y : X) : (fun r => T (line x y r)) = curve (T x) (Z x y) (T y) := by
  funext r
  ext i j : 1
  simp only [T,curve,Z,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,gamma,amp,
    tensor_line,map_add,map_mul,Complex.conj_ofReal,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem S_purity (x : X) : S x = 16*Paper16.P₁ x := by
  unfold S T
  rw [smul_mul_assoc,mul_smul_comm,trace_smul, trace_smul]
  change ((4:ℂ)*(4*(gamma (tensorX x) 1 * gamma (tensorX x) 1).trace)).re =
    16*(gamma (tensorX x) 1 * gamma (tensorX x) 1).trace.re
  norm_num
  ring

theorem secondS (x y : X) : Second (fun r => S (line x y r))
    (2*(Z x y * Z x y).trace.re + 4*(T x * T y).trace.re) := by
  let B := curve (T x) (Z x y) (T y)
  let V := velocity (Z x y) (T y)
  have he : (fun r => S (line x y r)) = fun r => (B r * B r).trace.re := by
    funext r
    unfold S
    rw [show T (line x y r) = B r from congrFun (T_line x y) r]
  rw [he]
  have h (r : ℝ) : D B (V r) r := curve_deriv _ _ _ _
  refine ⟨fun r => (V r * B r).trace.re + (B r * V r).trace.re, Eventually.of_forall ?_, ?_⟩
  · intro r
    simpa only [trace_add,Complex.add_re] using ((h r).mul (h r)).realTrace
  · have d : D V (T y+T y) 0 := velocity_deriv _ _ _
    have h₀ : B 0 = T x := by ext i j : 1; simp [B,curve]
    have v₀ : V 0 = Z x y := by ext i j : 1; simp [V,velocity]
    have g := ((d.mul (h 0)).realTrace).add (((h 0).mul d).realTrace)
    rw [h₀,v₀,add_mul,mul_add,trace_add,trace_add,trace_add,trace_add,
        trace_mul_comm (T y) (T x)] at g
    simp only [Complex.add_re] at g
    convert g using 1
    ring


/-- Top cluster trace. The projector is differentiated along with the field. -/
theorem secondL (u : Finset A) (t : A → ℝ) (P : ℝ → Mat A) (x y : X)
    (fp : Follows P (fun r => T (line x y r)))
    (p0 : P 0 = proj u) (t0 : T x = ref t)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    Second (fun r => L (P r) (line x y r))
      (2 * (proj u * T y).trace.re + 2 * ∑ i, ∑ j, MovingTrace.term u t (Z x y) i j) := by
  let B := curve (ref t) (Z x y) (T y)
  let V := velocity (Z x y) (T y)
  rw [T_line,t0] at fp
  have he : (fun r => L (P r) (line x y r)) = fun r => (P r * B r).trace.re := by
    funext r
    unfold L
    rw [show T (line x y r) = B r from congrFun ((T_line x y).trans (by rw [t0])) r]
  rw [he]
  refine ⟨deriv (fun r => (P r * B r).trace.re), ?_,
    on_curve u t P _ _ fp p0 (Zhermitian x y) gap⟩
  change Follows P B at fp
  unfold Follows at fp
  filter_upwards [fp,eventually_eventually_nhds.mpr fp] with r hr h
  have hv : D B (V r) r := curve_deriv _ _ _ _
  exact (MovingTrace.first hr.1.choose_spec hv (h.mono fun _ e => e.2.1) hr.2.2).differentiableAt.hasDerivAt

/-- Twice the mixed exterior product in ordered tensor coordinates. -/
def mixed (x y : X) (i : Eight) :=
  ∑ s ∈ choices, eps (rep s) *
    (tensorX x ((i ∘ rep s) ∘ Sum.inl) * tensorX y ((i ∘ rep s) ∘ Sum.inr) +
     tensorX y ((i ∘ rep s) ∘ Sum.inl) * tensorX x ((i ∘ rep s) ∘ Sum.inr))

theorem exterior_line (x y : X) (i : Eight) (r : ℝ) :
    antisym (tensorX (line x y r)) i =
    antisym (tensorX x) i + (r:ℂ)*mixed x y i + (r:ℂ)^2*antisym (tensorX y) i := by
  simp only [antisym,Purity16.term,copies,mixed,tensor_line, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

def HW (x y : X) : ℝ :=
  (∑ i : Eight, (2*‖mixed x y i‖^2 +
    4*(conj (antisym (tensorX x) i)*antisym (tensorX y) i).re)) / 70

theorem W_tensor (x : X) : W x = wedgeSq (tensorX x) := by
  unfold tensorX
  rw [pair_wedge _ (load_grade x),DeletionFock16.split_total]
  rfl

theorem secondW (x y : X) : Second (fun r => W (line x y r)) (HW x y) := by
  simp only [W_tensor, wedgeSq, HW, exterior_line, div_eq_inv_mul]
  apply Second.scale
  apply Second.sum
  intro i
  exact norm_poly _ _ _

def lagrange (a b c : ℝ) (P : Mat A) (x : X) :=
  W x - 4*a*N x - b*S x - 2*c*L P x

/-- The actual directional Hessian with arbitrary real and imaginary parts
of both the base vector and the variation. -/
theorem secondVariation (a b c : ℝ) (u : Finset A) (t : A → ℝ)
    (P : ℝ → Mat A) (x y : X)
    (fp : Follows P (fun r => T (line x y r)))
    (p0 : P 0 = proj u) (t0 : T x = ref t)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    HasDerivAt (deriv (fun r => lagrange a b c (P r) (line x y r)))
      (HW x y - 4*a*(2*N y) -
        b*(2*(Z x y * Z x y).trace.re + 4*(T x * T y).trace.re) -
        2*c*(2*(proj u * T y).trace.re + 2*∑ i, ∑ j, MovingTrace.term u t (Z x y) i j)) 0 :=
  (((secondW x y).sub ((secondN x y).scale (4*a))).sub
    ((secondS x y).scale b) |>.sub
      ((secondL u t P x y fp p0 t0 gap).scale (2*c))).at_zero

end FieldHessian

#print axioms FieldHessian.S_purity
#print axioms FieldHessian.secondVariation
