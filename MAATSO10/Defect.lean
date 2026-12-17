import MAATSO10.Contraction

noncomputable section
namespace MAAT

theorem gram_transpose_norm {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) :
    sqNorm (gram A) = sqNorm (gram (fun j i => A i j)) := by
  simp only [sqNorm,gram,pow_two,Finset.sum_mul_sum]
  -- exchange the places of the two outer and two inner summations
  simp_rw [← Fintype.sum_prod_type']
  let swap : (ι × ι × κ × κ) ≃ (κ × κ × ι × ι) :=
    ⟨fun ⟨a,b,c,d⟩ => (c,d,a,b), fun ⟨a,b,c,d⟩ => (c,d,a,b),
      fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp swap]
  refine Finset.sum_congr rfl fun ⟨i,j,k,l⟩ _ => ?_
  dsimp [swap]
  ring

theorem norm_ordered (X : Four) :
    S (fun a b c d => e X a b c d ^ 2) = 24 * N X := by
  simp only [N,sqNorm,Q,S,Fintype.sum_prod_type]; ring

theorem D_nonneg (X : Four) : 0 ≤ D X := by
  let A := slices X
  let U (t : Tri) (i : Axis) := A i t
  have mass : (∑ t, lenSq (U t)) = 24 * N X := by
    unfold lenSq
    rw [Finset.sum_comm, ← norm_ordered]
    simp only [S,U,A,slices,Fintype.sum_prod_type]
  have sums : ∀ t, 4 * (∑ r, (gram U t r)^2) ≤ lenSq (U t) * (24 * N X) := by
    intro t
    rw [← norm_ordered]
    have h := contraction_bound (e_alt X) (U t)
    simpa only [sqA,contraction,gram,U,A,slices,Fintype.sum_prod_type] using h
  have total := Finset.sum_le_sum (s := Finset.univ) fun t _ => sums t
  rw [← Finset.mul_sum, ← Finset.sum_mul, mass] at total
  have rel : sqNorm (T X) = sqNorm (gram U) / 36 := by
    rw [show sqNorm (gram U) = sqNorm (gram A) from (gram_transpose_norm A).symm]
    simp only [A,sqNorm,T,div_pow, ← Finset.sum_div]
    norm_num
  change 4 * sqNorm (gram U) ≤ _ at total
  rw [D,rel]
  linarith only [total]

end MAAT
