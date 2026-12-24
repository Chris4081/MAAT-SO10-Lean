import MAATSO10.Paper
import MAATSO10.Fourth

/-! Extra review of the signed Cayley coordinates and the directional
fourth derivative. No assumptions beyond those in the paper. -/
noncomputable section
namespace ConventionReview
open MAAT
open scoped Matrix

/-- Turn the passive change of basis into the active action on components. -/
def active (g : Rotation) (x : Four) : Four := changeAxes gᵀ x

theorem active_one (x : Four) : active 1 x = x := by
  have e : liftPair 1 = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases ik : i = k <;> by_cases jl : j = l <;>
      simp [liftPair, Matrix.one_apply, ik, jl]
  apply op_injective
  rw [active, Matrix.transpose_one, change_op, e, Matrix.transpose_one, one_mul, mul_one]

theorem active_mul (g h : Rotation) (x : Four) :
    active (g*h) x = active g (active h x) := by
  simp only [active, change_mul, Matrix.transpose_mul]

theorem moves_iff (g : Rotation) (x y : Four) :
    Moves g x y ↔ gᵀ*g = 1 ∧ g.det = 1 ∧ y = active g x := by
  have eq : op (active g x) = liftPair g * op x * (liftPair g)ᵀ := by
    rw [active, change_op, lift_trans, Matrix.transpose_transpose]
  constructor
  · intro h
    exact ⟨h.1,h.2.1,op_injective (h.2.2.trans eq.symm)⟩
  · rintro ⟨hg,hd,rfl⟩
    exact ⟨hg,hd,eq⟩

theorem active_orbit {v : ℝ} (hv : 0 < v) (x : Four) :
    (∃ g : Rotation, gᵀ*g = 1 ∧ g.det = 1 ∧ x = active g (X₀ v)) ↔
    (∑ s, (x s)^2) = v^2 ∧ D x = 0 := by
  simpa only [Orbit, moves_iff, N_coords] using orbit_iff hv x

def realI (n : ℕ) : ℤ :=
  if n % 4 == 0 then 1 else if n % 4 == 2 then -1 else 0

theorem realI_spec (n : ℕ) (hn : n ≤ 4) :
    (realI n : ℝ) = (Complex.I ^ n).re := by
  interval_cases n <;> norm_num [realI, pow_succ, Complex.mul_re, Complex.mul_im]

-- A base-four digit records neither, first, second or both axes of a plane.
def whole (d : ℕ) : Bool := d == 0 || d == 3
def singleAxis (d : ℕ) : Bool := d == 1 || d == 2

/-- Increasing-coordinate expansion of omega^2/2 + Re Omega on four planes.
The first term chooses two whole planes. In the second term each choice of
a second axis contributes one factor of i. Higher bits give zero. -/
def planeCoeff (k : ℕ) : ℤ :=
  if k < 256 then
    let a := k % 4
    let b := k / 4 % 4
    let c := k / 16 % 4
    let d := k / 64 % 4
    (if whole a && whole b && whole c && whole d && a+b+c+d == 6 then 1 else 0) +
    (if singleAxis a && singleAxis b && singleAxis c && singleAxis d then
      realI (a+b+c+d-4) else 0)
  else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem coefficient (k : ℕ) : cayleyCoeff k = planeCoeff k := by
  by_cases hk : k < 256
  · have e : ∀ i : Fin 256, cayleyCoeff i.val = planeCoeff i.val := by decide +kernel
    exact e ⟨k,hk⟩
  · rw [planeCoeff, if_neg hk]
    simp [cayleyCoeff]
    omega

theorem cayley_form : phi = integerForm planeCoeff :=
  congrArg integerForm (funext coefficient)

/-- At every blade with one index in each of the four planes, the actual
coefficient is the real part of the corresponding power of i. -/
theorem volume_term (k : ℕ) (hk : k < 256)
    (h : singleAxis (k % 4) && singleAxis (k / 4 % 4) &&
         singleAxis (k / 16 % 4) && singleAxis (k / 64 % 4)) :
    (cayleyCoeff k : ℝ) =
      (Complex.I ^ (k % 4 + k / 4 % 4 + k / 16 % 4 + k / 64 % 4 - 4)).re := by
  have ht := h
  simp [singleAxis] at ht
  have hw : whole (k % 4) = false := by simp [whole]; omega
  rw [coefficient, planeCoeff, if_pos hk]
  simp only [hw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h, zero_add]
  apply realI_spec
  omega

theorem convention_data :
    let x := integerForm planeCoeff
    N x = 14 ∧ C x = 168 ∧ tr4 x = 588 ∧ P x = 588 := by
  rw [← cayley_form]
  exact phi_data

/-- Pull a full derivative back to the affine line with velocity y. -/
theorem diagonal {f : Four → ℝ} (n : ℕ) (hf : ContDiff ℝ n f) (x y : Four) :
    iteratedDeriv n (f ∘ line x y) 0 =
      iteratedFDeriv ℝ n f x (fun _ => y) := by
  let g : ℝ →L[ℝ] Four := (1 : ℝ →L[ℝ] ℝ).smulRight y
  have hh : ContDiff ℝ n (fun z => f (x + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv n ((fun z => f (x + z)) ∘ g) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hh _ le_rfl,
    iteratedFDeriv_comp_add_left]
  simp [g]

theorem tensor_contrast (v a b l K : ℝ) (hv : 0 < v) :
    let T := iteratedFDeriv ℝ 4 (Vhat v a b l K) (X₀ v) -
             iteratedFDeriv ℝ 4 (V v a b l) (X₀ v)
    T (fun _ => y₀) = 0 ∧ T (fun _ => wPlus) = 216*K := by
  have hf : ContDiff ℝ (4 : ℕ) (Vhat v a b l K) :=
    (smoothV v a b l 4).add (contDiff_const.mul ((smoothC 4).pow 2))
  have hg := smoothV v a b l 4
  have h (y : Four) :
      iteratedDeriv 4 (fun t => Vhat v a b l K (line (X₀ v) y t) -
        V v a b l (line (X₀ v) y t)) 0 =
        iteratedFDeriv ℝ 4 (Vhat v a b l K) (X₀ v) (fun _ => y) -
        iteratedFDeriv ℝ 4 (V v a b l) (X₀ v) (fun _ => y) := by
    have hs : ContDiff ℝ (4 : ℕ) (line (X₀ v) y) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    change iteratedDeriv 4 ((Vhat v a b l K ∘ line (X₀ v) y) -
      (V v a b l ∘ line (X₀ v) y)) 0 = _
    rw [iteratedDeriv_sub (hf.comp hs).contDiffAt (hg.comp hs).contDiffAt,
        diagonal 4 hf, diagonal 4 hg]
  constructor
  · rw [ContinuousMultilinearMap.sub_apply, ← h]
    simp [blind_plane, iteratedDeriv_succ]
  · rw [ContinuousMultilinearMap.sub_apply, ← h]
    exact fourth_signal v a b l K hv

/-- The same stabilizer and the same threshold give the full three-jet,
a blind plane and a nonzero diagonal entry of the fourth derivative. -/
theorem simultaneous (v a b l : ℝ) (hv : 0 < v) (ha : 0 < a) (hl : 0 < l)
    (lo : Real.sqrt 14 / 4 < |b| / a) (hi : |b| / a < 8 / 3) :
    V v a b l (XC v b) < V v a b l (X₀ v) ∧
    N y₀ = 1 ∧ N wPlus = 1 ∧
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K > K₀,
      let F := Vhat v a b l K
      let T := iteratedFDeriv ℝ 4 F (X₀ v) - iteratedFDeriv ℝ 4 (V v a b l) (X₀ v)
      Invariant F ∧ DegreeLE 6 F ∧ ¬ DegreeLE 5 F ∧
      (∀ x, (∀ y, F x ≤ F y) ↔ N x = v^2 ∧ D x = 0) ∧
      (∀ x, Orbit v x → ∀ j ≤ 3,
        iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j (V v a b l) x) ∧
      (∀ r z, F (line (X₀ r) y₀ z) = V v a b l (line (X₀ r) y₀ z)) ∧
      T (fun _ => y₀) = 0 ∧ T (fun _ => wPlus) = 216*K ∧ 0 < 216*K := by
  obtain ⟨K₀,h₀,h⟩ := (paper_v11 v a b l hv ha hl lo hi).2.2
  refine ⟨cayley_counterexample ⟨hv,ha,hl,lo,hi⟩, dirs_norm 0, wPlus_norm, K₀,h₀,?_⟩
  intro K hk
  obtain ⟨⟨inv,_,jets⟩,ground,d6,d5⟩ := h K hk
  obtain ⟨z,s⟩ := tensor_contrast v a b l K hv
  refine ⟨inv,d6,d5,fun x => (ground x).trans (orbit_iff hv x),jets,
    blind_plane v a b l K,z,s,?_⟩
  exact mul_pos (by norm_num) (lt_of_le_of_lt h₀ hk)

end ConventionReview
end

#check MAAT.blade_card
#check MAAT.N_coords
#print ConventionReview.active
#check ConventionReview.active_one
#check ConventionReview.active_mul
#check ConventionReview.moves_iff
#check ConventionReview.active_orbit
#print ConventionReview.planeCoeff
#check ConventionReview.volume_term
#check ConventionReview.coefficient
#check ConventionReview.cayley_form
#check ConventionReview.convention_data
#check ConventionReview.diagonal
#check ConventionReview.tensor_contrast
#check ConventionReview.simultaneous
#print axioms MAAT.blade_card
#print axioms MAAT.N_coords
#print axioms ConventionReview.active_one
#print axioms ConventionReview.active_mul
#print axioms ConventionReview.moves_iff
#print axioms ConventionReview.active_orbit
#print axioms ConventionReview.volume_term
#print axioms ConventionReview.realI_spec
#print axioms ConventionReview.coefficient
#print axioms ConventionReview.cayley_form
#print axioms ConventionReview.convention_data
#print axioms ConventionReview.diagonal
#print axioms ConventionReview.tensor_contrast
#print axioms ConventionReview.simultaneous
#print axioms MAAT.fourth_signal
#print axioms MAAT.wPlus_norm
#print axioms MAAT.blind_plane
#print axioms MAAT.orbit_iff
#print axioms MAAT.paper_v11
