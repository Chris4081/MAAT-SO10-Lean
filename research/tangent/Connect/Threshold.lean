import Connect.Bridge
import Connect.BlockReal
import Connect.NearExtra

/- Assemble the two independent approaches to a spectral exclusion.
   The finite equality check and the wide-radius estimate are explicit
   premises unless the conclusion is a disjunction. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89
set_option maxHeartbeats 5500000

def Triangle : Prop := ∀ i j : Fin 210, i ≤ j →
    residual (axis (i,false)+axis (j,false))=0 ∧ residual (axis (i,true)+axis (j,true))=0

theorem finite_bridge (h : Triangle) : FiniteCheck := channel_check (triangle_check h)

theorem separation (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) (off : ¬ Hits x) (U : Matrix10) (hu : Nearest x U) :
    0.009604 < gapSq x U ∨
    ((∃ u : Input, N u = 1 ∧ Normal u ∧ margin u ≤ -0.1 ∧ residual u ≤ -0.1) ∧
     ∃ i j : Fin 210, i ≤ j ∧ ∃ c : Bool, residual (axis (i,c)+axis (j,c)) ≠ 0) := by
  rcases lt_or_ge 0.009604 (gapSq x U) with a|a
  · exact Or.inl a
  right
  have b := curvature_obstruction x n p q off U hu a
  refine ⟨b,?_⟩
  by_contra! contra
  have h : Triangle := fun i j ij => ⟨contra i j ij false,contra i j ij true⟩
  obtain ⟨u,_,nor,strict,_⟩ := b
  linarith only [strict,margin_nonneg (finite_bridge h) u nor]

theorem conditional_small (h : Triangle) (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (w : ∃ U, Unitary16.Unitary U ∧ gapSq x U ≤ 0.009604) :
    972*P₂ x ≤ 89 ∧ (972*P₂ x = 89 ↔ Hits x) := by
  obtain ⟨V,hv,d⟩ := w
  obtain ⟨U,hu⟩ := nearest_exists x
  have f := conditional_distance (finite_bridge h) x n p U hu ((hu.2 V hv).trans d)
  have z : 0 ≤ gapSq x U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith only [f,z],
    fun b => (nearest_zero x U hu).mp (by linarith only [f,z,b]),
    fun b => ((orbit_iff _).mp b).2.2.2⟩

theorem small_spectrum (h : Triangle) (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (sm : distanceSq x ≤ 1/100000) :
    972*P₂ x ≤ 89 ∧ (972*P₂ x = 89 ↔ Hits x) := by
  rcases lt_or_ge (972*P₂ x) 89 with a|a
  · exact ⟨a.le,fun b => False.elim (a.ne b),fun b => ((orbit_iff _).mp b).2.2.2⟩
  obtain ⟨U,hu,b⟩ := nearChallenge x n p a sm
  apply conditional_small h x n p
  exact ⟨U,hu,by unfold gapSq;linarith only [sm,b]⟩

/-- This statement has no external Hessian or matrix premise. -/
theorem tensor_near (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : 89 ≤ 972*p₂ ψ) :
    ∃ U : Matrix10, Nearest (compress ψ) U ∧
      let g := ∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2
      let D := distanceSq (compress ψ)
      g ≤ 150*(89+28*D-972*p₂ ψ) ∧
      (D ≤ 1/8500 → g ≤ 960*D) ∧ (D ≤ 1/100000 → g ≤ 600*D) := by
  let x := compress ψ
  have nx : N x = 1 := by
    unfold x N
    rw [← load_norm,←tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ x = 7/54 := by rw [P₁,show tensor (load x) = ψ from tensor_compress ψ alt,p]
  have e : P₂ x = p₂ ψ := by rw [P₂,show tensor (load x) = ψ from tensor_compress ψ alt]
  have qx : 89 ≤ 972*P₂ x := by rw [e];exact q
  obtain ⟨U,h⟩ := nearest_exists x
  refine ⟨U,h,?_⟩
  have d : compress (Unitary16.act U ψ) = Cut16.move U x := by
    unfold Cut16.move x
    rw [tensor_compress ψ alt]
  rw [d,←e]
  refine ⟨(joined x nx px U h).1,?_,?_⟩
  · intro l
    obtain ⟨V,hv,t⟩ := extraChallenge x nx px qx l
    exact (h.2 V hv).trans t
  · intro l
    obtain ⟨V,hv,t⟩ := nearChallenge x nx px qx l
    exact (h.2 V hv).trans t

/-- An orbit-angle estimate supported by external rational matrices.
    This is a proposition to prove, not a declaration of its truth. -/
def WideTube : Prop := ∀ x : Input, N x = 1 → P₁ x = 7/54 →
  ∀ U, Nearest x U → ∀ s : ℝ, 0 < s → gapSq x U = 2*(1-s) →
    8/9 ≤ s^2 → s^2 < 1 → 972*P₂ x < 89-3/10*s^2*(1-s^2)

theorem wide_distance (h : WideTube) (x : Input) (n : N x = 1)
    (p : P₁ x = 7/54) (q : 89 ≤ 972*P₂ x) (off : ¬ Hits x)
    (U : Matrix10) (hu : Nearest x U) :
    0.11438 < gapSq x U := by
  by_contra! bad
  have pos : 0 < gapSq x U := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Ne.symm (mt (nearest_zero x U hu).mp off))
  have a : ∑ i, ‖Cut16.move U x i - starState i‖^2 < 2 := lt_of_le_of_lt bad (by norm_num)
  obtain ⟨s,_,sp,_,_,_,_,d⟩ := transversal x n U hu.1 hu.2 a
  change gapSq x U = _ at d
  have sl : 0.94281 ≤ s := by linarith only [d,bad]
  have sg : 8/9 ≤ s^2 := by linarith only [pow_le_pow_left₀ (by norm_num) sl 2]
  have su : s^2 < 1 := by nlinarith only [sp,show s < 1 by linarith only [d,pos]]
  have hit := h x n p U hu s sp d sg su
  linarith only [hit,q,mul_pos (sq_pos_of_pos sp) (sub_pos.mpr su)]

theorem wide_spectrum (h : WideTube) (x : Input) (n : N x = 1)
    (p : P₁ x = 7/54) (q : 89 ≤ 972*P₂ x) (off : ¬ Hits x) :
    1/8500 < distanceSq x ∧ 1/800 < budget x := by
  obtain ⟨U,hu⟩ := nearest_exists x
  have g := wide_distance h x n p q off U hu
  constructor
  · by_contra! l
    obtain ⟨V,hv,f⟩ := extraChallenge x n p q l
    linarith only [g,(hu.2 V hv).trans f,l]
  · by_contra! b
    obtain ⟨V,hv,f⟩ := Better.near88 x n p (show budget x ≤ 0.00125 by linarith only [b])
    linarith only [g,(hu.2 V hv).trans f,b]
end Connect
#check Connect.finite_bridge
#print axioms Connect.finite_bridge
#check Connect.separation
#print axioms Connect.separation
#check Connect.conditional_small
#print axioms Connect.conditional_small
#check Connect.small_spectrum
#print axioms Connect.small_spectrum
#check Connect.tensor_near
#print axioms Connect.tensor_near
#check Connect.wide_distance
#print axioms Connect.wide_distance
#check Connect.wide_spectrum
#print axioms Connect.wide_spectrum
