import Connect.ClosestGen

/- Tangent tests in unscaled blade coordinates. The square roots of 24
   cancel between tensor dualization and coordinate compression. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 Finset
open scoped Matrix InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

def updateTerm (x : Input) (v : Four) (i : I) (j : Orb) : ℂ :=
  let w := Function.update v i j
  orient w * load x (supp w)

theorem generator_blade (A : Matrix10) (x : Input) (k : Fin 210) :
    let v := labels (numbering k)
    generator A x k = ∑ i, ∑ j : Orb, A (v i) j * updateTerm x v i j := by
  dsimp only [generator,compress,insertA,updateTerm,tensor]
  have h : (Real.sqrt 24 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_div_cancel₀ _ h]

def tangentTest (z x : Input) : Matrix10 →ₗ[ℝ] ℝ where
  toFun := fun A => ∑ i, inner ℝ (z i) (generator A x i)
  map_add' := by
    intro A B
    simp only [generator_blade,Pi.add_apply,add_mul,sum_add_distrib,inner_add_right]
  map_smul' := by
    intro r A
    simp only [generator_blade,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,
      real_inner_smul_right,← Finset.mul_sum,RingHom.id_apply,smul_eq_mul]

def stepMatrix (a b : Orb) : Matrix10 :=
  fun i j => if a=i then if b=j then 1 else 0 else 0

def reTest (a b : Orb) : Matrix10 := stepMatrix a b - stepMatrix b a
def imTest (a b : Orb) : Matrix10 := Complex.I • (stepMatrix a b + stepMatrix b a)

theorem reTest_skew (a b : Orb) : (Matrix.of (reTest a b))ᴴ = -(Matrix.of (reTest a b)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.neg_apply,reTest,stepMatrix,
    Pi.sub_apply,Complex.star_def,map_sub]
  split_ifs <;> simp

theorem imTest_skew (a b : Orb) : (Matrix.of (imTest a b))ᴴ = -(Matrix.of (imTest a b)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.neg_apply,imTest,stepMatrix,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,Complex.star_def,map_add,map_mul,Complex.conj_I]
  split_ifs <;> simp

theorem step_expansion (Z : Matrix10) :
    ∑ a, ∑ b, Z a b • stepMatrix a b = Z := by
  funext i j
  simp [sum_apply,stepMatrix]

theorem skew_expansion (A : Matrix10) (skew : (Matrix.of A)ᴴ = -(Matrix.of A)) :
    ∑ a, ∑ b, ((A a b).re • reTest a b + (A a b).im • imTest a b) = A+A := by
  have e (a b : Orb) :
      (A a b).re • reTest a b + (A a b).im • imTest a b =
        A a b • stepMatrix a b + A b a • stepMatrix b a := by
    have r : conj (A a b) = -A b a := congrFun (congrFun skew b) a
    have t : A b a = -conj (A a b) := by rw [r,neg_neg]
    rw [t,reTest,imTest]
    funext i j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Complex.real_smul,smul_eq_mul]
    rw [show conj (A a b) = ↑(A a b).re - ↑(A a b).im * Complex.I by
          simpa [sub_eq_add_neg] using (Complex.re_add_im (conj (A a b))).symm]
    conv_rhs => lhs; lhs; rw [← Complex.re_add_im (A a b)]
    ring
  simp only [e,sum_add_distrib]
  rw [step_expansion, sum_comm,step_expansion]

theorem finite_tangents (x z : Input) :
    (∀ A : Matrix10, (Matrix.of A)ᴴ = -(Matrix.of A) →
      (∑ i, inner ℝ (z i) (generator A x i)) = 0) ↔
    (∀ a b : Orb, a < b → (∑ i, inner ℝ (z i) (generator (reTest a b) x i)) = 0) ∧
    (∀ a b : Orb, a ≤ b → (∑ i, inner ℝ (z i) (generator (imTest a b) x i)) = 0) := by
  let L := tangentTest z x
  constructor
  · intro h
    exact ⟨fun a b _ => h _ (reTest_skew a b),fun a b _ => h _ (imTest_skew a b)⟩
  rintro ⟨r,s⟩ A hs
  have re0 (a b : Orb) : L (reTest a b) = 0 := by
    rcases lt_trichotomy a b with h|h|h
    · exact r a b h
    · simp [reTest,h]
    · have eq : reTest a b = -(reTest b a) := by rw [reTest,reTest,neg_sub]
      rw [eq,map_neg,show L (reTest b a) = 0 from r b a h,neg_zero]
  have im0 (a b : Orb) : L (imTest a b) = 0 := by
    rcases le_total a b with h|h
    · exact s a b h
    · rw [show imTest a b = imTest b a by rw [imTest,imTest,add_comm]]
      exact s b a h
  have e := congrArg L (skew_expansion A hs)
  simp only [map_sum,map_add,map_smul,re0,im0,smul_zero,add_zero,sum_const_zero] at e
  change L A = 0
  linarith only [e]

end Connect
#check Connect.generator_blade
#print axioms Connect.generator_blade
#check Connect.reTest_skew
#print axioms Connect.reTest_skew
#check Connect.imTest_skew
#print axioms Connect.imTest_skew
#check Connect.step_expansion
#print axioms Connect.step_expansion
#check Connect.skew_expansion
#print axioms Connect.skew_expansion
#check Connect.finite_tangents
#print axioms Connect.finite_tangents
