import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! Paper III (3). Variation of the selected trace. No simplicity within
either cluster is required. Differentiability of a commuting projector
path is an explicit hypothesis, with the identities imposed locally. -/

noncomputable section
namespace MovingTrace
open Filter Matrix
open scoped Topology ComplexConjugate

variable {ι : Type} [Fintype ι]
abbrev Mat (ι : Type) := Matrix ι ι ℂ

def D (A : ℝ → Mat ι) (V : Mat ι) (s : ℝ) :=
  ∀ i j, HasDerivAt (fun r => A r i j) (V i j) s

variable {A B : ℝ → Mat ι} {V W : Mat ι} {s : ℝ}

theorem D.mul (ha : D A V s) (hb : D B W s) :
    D (fun r => A r * B r) (V * B s + A s * W) s := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hb k j)

theorem D.realTrace (h : D A V s) :
    HasDerivAt (fun r => (A r).trace.re) V.trace.re s := by
  have h' : HasDerivAt (fun r => (A r).trace) V.trace s :=
    HasDerivAt.fun_sum fun i _ => h i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h'

omit [Fintype ι] in
theorem D.equal (ha : D A V s) (hb : D B W s) (he : A =ᶠ[𝓝 s] B) :
    V = W := by
  ext i j : 1
  apply HasDerivAt.unique (ha i j)
  exact (hb i j).congr_of_eventuallyEq (he.mono fun r e => congrArg (fun m => m i j) e)

theorem tangent_trace (P T Q : Mat ι) (idem : P*P=P) (com : T*P=P*T)
    (tang : Q*P+P*Q=Q) : (Q*T).trace = 0 := by
  have tq : Q*P*P + P*Q*P = Q*P := by rw [← add_mul, tang]
  rw [mul_assoc, idem] at tq
  have zero : P*Q*P=0 := add_left_cancel (tq.trans (add_zero _).symm)
  have aux : (Q*P*T).trace = 0 := by
    calc
      _ = (Q*P*P*T).trace := by rw [mul_assoc Q P P, idem]
      _ = (Q*P*T*P).trace := by rw [mul_assoc (Q*P) T P, com, ← mul_assoc]
      _ = (P*(Q*P)*T).trace := trace_mul_cycle _ _ _
      _ = 0 := by rw [← mul_assoc, zero, zero_mul, trace_zero]
  have aux' := congrArg (fun m : Mat ι => (m*T).trace) tang
  change ((Q*P+P*Q)*T).trace = (Q*T).trace at aux'
  rw [add_mul,trace_add,aux,trace_mul_cycle,com,trace_mul_comm,
      ← mul_assoc,aux,zero_add] at aux'
  exact aux'.symm

/-- Only the projector motion in the first derivative cancels. -/
theorem first (hP : D A V s) (hT : D B W s)
    (hi : ∀ᶠ r in 𝓝 s, A r * A r = A r) (hc : B s * A s = A s * B s) :
    HasDerivAt (fun r => (A r * B r).trace.re) (A s * W).trace.re s := by
  have e := (hP.mul hP).equal hP hi
  have h := (hP.mul hT).realTrace
  rwa [trace_add,tangent_trace _ _ _ hi.self_of_nhds hc e,zero_add] at h

variable [DecidableEq ι]

def proj (u : Finset ι) : Mat ι := diagonal fun i => if i ∈ u then 1 else 0
def ref (t : ι → ℝ) : Mat ι := diagonal fun i => (t i : ℂ)
def term (u : Finset ι) (t : ι → ℝ) (Z : Mat ι) (i j : ι) : ℝ :=
  if i ∈ u ∧ j ∉ u then ‖Z i j‖^2 / (t i - t j) else 0

/-- Exact derivative contribution across a strict spectral gap. -/
theorem correction (u : Finset ι) (t : ι → ℝ) (Q Z : Mat ι)
    (hz : ∀ i j, Z j i = conj (Z i j))
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i)
    (hp : Q*proj u + proj u*Q = Q)
    (hc : Z*proj u + ref t*Q = Q*ref t + proj u*Z) :
    (Q*Z).trace.re = 2 * ∑ i, ∑ j, term u t Z i j := by
  have upper (i j) (hi : i ∈ u) (hj : j ∉ u) :
      (Q i j * Z j i).re = term u t Z i j ∧ (Q j i * Z i j).re = term u t Z i j := by
    have d : ((t i : ℂ) - t j) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (gap i hi j hj).ne'
    have h1 := congrArg (fun m : Mat ι => m i j) hc
    have h2 := congrArg (fun m : Mat ι => m j i) hc
    simp [proj,ref,mul_diagonal,diagonal_mul,hi,hj] at h1 h2
    have e1 : Q i j = Z i j / ((t i : ℂ) - t j) := by
      apply (eq_div_iff d).mpr
      linear_combination h1
    have e2 : Q j i = Z j i / ((t i : ℂ) - t j) := by
      apply (eq_div_iff d).mpr
      linear_combination -h2
    rw [e1,e2, hz i j,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (conj _),
        Complex.mul_conj, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    simp [term,hi,hj,Complex.sq_norm]
  have cell (i j) : (Q i j * Z j i).re = term u t Z i j + term u t Z j i := by
    have h := congrArg (fun m : Mat ι => m i j) hp
    by_cases hi : i ∈ u <;> by_cases hj : j ∈ u
    · simp [proj,mul_diagonal,diagonal_mul,hi,hj] at h
      simp [h,term,hi,hj]
    · rw [(upper i j hi hj).1]
      simp [term,hi,hj]
    · rw [(upper j i hj hi).2]
      simp [term,hi,hj]
    · simp [proj,mul_diagonal,diagonal_mul,hi,hj] at h
      simp [← h,term,hi,hj]
  simp only [trace,diag_apply,mul_apply,Complex.re_sum,cell,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => term u t Z j i),two_mul]


/-- A local differentiable projector. No derivative formula is assumed. -/
def Follows (P T : ℝ → Mat ι) :=
  ∀ᶠ r in 𝓝 (0:ℝ), (∃ Q, D P Q r) ∧ P r * P r = P r ∧ T r * P r = P r * T r

/-- Paper III (3), in a natural basis at the center. Only a local
differentiable selection is needed, with no second derivative of P. -/
theorem second (u : Finset ι) (t : ι → ℝ)
    (P T T' : ℝ → Mat ι) (Z Y : Mat ι)
    (fp : Follows P T)
    (p0 : P 0 = proj u) (t0 : T 0 = ref t)
    (dt : ∀ᶠ r in 𝓝 (0:ℝ), D T (T' r) r)
    (z0 : T' 0 = Z) (ddt : D T' (Y+Y) 0)
    (hz : ∀ i j, Z j i = conj (Z i j))
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    HasDerivAt (deriv (fun r => (P r * T r).trace.re))
      (2 * (proj u * Y).trace.re + 2 * ∑ i, ∑ j, term u t Z i j) 0 := by
  unfold Follows at fp
  obtain ⟨Q,hQ⟩ := fp.self_of_nhds.1
  have hp := (hQ.mul hQ).equal hQ (fp.mono fun _ h => h.2.1)
  have hc := (dt.self_of_nhds.mul hQ).equal (hQ.mul dt.self_of_nhds)
    (fp.mono fun _ h => h.2.2)
  rw [p0] at hp
  rw [p0,t0,z0] at hc
  have h := (hQ.mul ddt).realTrace
  rw [p0,z0,mul_add,trace_add,Complex.add_re,correction u t Q Z hz gap hp hc,
      trace_add,Complex.add_re,← two_mul,add_comm] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [fp,dt,eventually_eventually_nhds.mpr fp] with r hr hT hh
  exact (first hr.1.choose_spec hT (hh.mono fun _ g => g.2.1) hr.2.2).deriv

def curve (X Z Y : Mat ι) (r : ℝ) : Mat ι :=
  Matrix.of fun i j => X i j + (r:ℂ)*Z i j + (r:ℂ)^2*Y i j

def velocity (Z Y : Mat ι) (r : ℝ) : Mat ι :=
  Matrix.of fun i j => Z i j + (2:ℂ)*(r:ℂ)*Y i j

omit [Fintype ι] [DecidableEq ι] in
theorem curve_deriv (X Z Y : Mat ι) (r : ℝ) :
    D (curve X Z Y) (velocity Z Y r) r := by
  intro i j
  have h := (hasDerivAt_id' r).ofReal_comp
  have g := ((h.mul_const (Z i j)).const_add (X i j)).add ((h.pow 2).mul_const (Y i j))
  simpa [curve,velocity,Pi.pow_def] using g

omit [Fintype ι] [DecidableEq ι] in
theorem velocity_deriv (Z Y : Mat ι) (r : ℝ) : D (velocity Z Y) (Y+Y) r := by
  intro i j
  have g := ((((hasDerivAt_id' r).ofReal_comp.const_mul (2:ℂ)).mul_const (Y i j))).const_add (Z i j)
  simpa [velocity,two_mul] using g

theorem on_curve (u : Finset ι) (t : ι → ℝ) (P : ℝ → Mat ι) (Z Y : Mat ι)
    (fp : Follows P (curve (ref t) Z Y))
    (p0 : P 0 = proj u)
    (hz : ∀ i j, Z j i = conj (Z i j))
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    HasDerivAt (deriv (fun r => (P r * curve (ref t) Z Y r).trace.re))
      (2 * (proj u * Y).trace.re + 2 * ∑ i, ∑ j, term u t Z i j) 0 := by
  apply second u t P _ (velocity Z Y) Z Y fp p0 _ _ _ (velocity_deriv _ _ _) hz gap
  · ext i j : 1
    simp [curve]
  · exact Eventually.of_forall (curve_deriv _ _ _)
  · ext i j : 1
    simp [velocity]

omit [Fintype ι] in

theorem term_nonneg (u : Finset ι) (t : ι → ℝ) (Z : Mat ι)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) (i j : ι) : 0 ≤ term u t Z i j := by
  unfold term
  split
  · next h => exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (gap i h.1 j h.2).le)
  · exact le_rfl

end MovingTrace
#print axioms MovingTrace.second
#print axioms MovingTrace.on_curve
