import ProjectionCompatibility.KernelPf
namespace FullPf
open Matrix Equiv Finset
noncomputable section
variable {K M : Type*} [Field K] [Fintype M] {r : ℕ}

def g (D : Matrix M M K) (F : Matrix (Rows r) M K) := pf (F * D * Fᵀ)

def alt (r : ℕ) (D : Matrix M M K) : (M → K) [⋀^Rows r]→ₗ[K] K :=
  (denom K r)⁻¹ • ∑ f : Fin r → M × M, (∏ i, D (f i).1 (f i).2) •
    (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft K K (sel f)))

omit [Fintype M] in
lemma eval_sum {J : Type*} (s : Finset J)
    (A : J → (M → K) [⋀^Rows r]→ₗ[K] K) (F : Rows r → M → K) :
    (∑ j ∈ s, A j) F = ∑ j ∈ s, A j F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,AlternatingMap.add_apply,ih]

theorem alt_apply (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    alt r D F = g D F := by
  rw [g,pf_gram,alt,AlternatingMap.smul_apply,eval_sum]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rfl

theorem g_left (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (A : Matrix (Rows r) (Rows r) K) : g D (A * F) = A.det * g D F := pf_left D F A

theorem g_dependent (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (h : ¬ LinearIndependent K (fun i => F i)) : g D F = 0 := by
  rw [← alt_apply]
  exact (alt r D).map_linearDependent _ h

theorem g_row_action (D : Matrix M M K) (F : Matrix (Rows r) M K)
    (i : Rows r) (a : Rows r → K) :
    g D (F.updateRow i (a ᵥ* F)) = a i * g D F := by
  let I : Matrix (Rows r) (Rows r) K := 1
  have he : a = ∑ j, a j • I j := by
    funext j
    simp [I,Finset.sum_apply,one_apply]
  have hdet : (I.updateRow i a).det = a i := by
    conv_lhs => rw [he,det_updateRow_sum]
    simp [I]
  have hh := g_left D F (I.updateRow i a)
  rw [hdet, updateRow_mul, show I * F = F from Matrix.one_mul F] at hh
  exact hh

end
section
open scoped Matrix
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}
noncomputable section

def cml (r : ℕ) (D : Matrix M M K) :
    ContinuousMultilinearMap K (fun _ : Rows r => M → K) K :=
  ⟨(alt r D).toMultilinearMap,by
    change Continuous (fun x : Rows r → M → K => alt r D (Matrix.of x))
    simp_rw [alt_apply,g,pf]
    simp only [mul_apply,transpose_apply,of_apply]
    fun_prop⟩

lemma cml_apply (D : Matrix M M K) (F : Rows r → M → K) :
    cml r D F = g D (Matrix.of F) := alt_apply _ _

def rowDer (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    (Rows r → M → K) →L[K] K := (cml r D).linearDeriv F

theorem frechet (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    HasFDerivAt (fun x : Rows r → M → K => g D (Matrix.of x)) (rowDer D F) F := by
  simp_rw [← cml_apply]
  exact (cml r D).hasFDerivAt F

theorem row_formula (D : Matrix M M K) (F H : Matrix (Rows r) M K) :
    rowDer D F H = ∑ i, g D (F.updateRow i (H i)) := by
  rw [rowDer, ContinuousMultilinearMap.linearDeriv_apply]
  exact sum_congr rfl fun _ _ => cml_apply _ _

theorem radial (D : Matrix M M K) (F : Matrix (Rows r) M K) :
    rowDer D F F = (2*r:ℕ) * g D F := by
  rw [row_formula]
  simp [Rows, Nat.mul_comm, nsmul_eq_mul]
end
end
end FullPf
