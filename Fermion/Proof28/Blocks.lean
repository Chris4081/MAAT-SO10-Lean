import Proof28.Defect
noncomputable section
namespace PairBox.Free
open Matrix Polynomial
open scoped Matrix ComplexConjugate

abbrev Cross := E × Fin 4
abbrev Two := V ⊕ Cross

-- In a mixed row the two low bits specify the chosen orbital of each pair.
def partner (i : Cross) : Cross := (i.1,i.2.rev)
def signM : Fin 4 → ℂ := ![-1,1,1,-1]
def mixed (z : CPair) : Matrix Cross Cross ℂ :=
  Matrix.of fun i j => if partner i = j then signM i.2 * z i.1 else 0
def amplitudes (z : CPair) : Matrix V V ℂ := Matrix.of
  ![![0, z 0, z 1, z 2, z 3], ![z 0, 0, z 4, z 5, z 6],
    ![z 1, z 4, 0, z 7, z 8], ![z 2,z 5,z 7,0,z 9], ![z 3,z 6,z 8,z 9,0]]
def contraction (z : CPair) : Matrix Two Two ℂ :=
  fromBlocks (amplitudes z) 0 0 (mixed z)
def gram {I : Type} [Fintype I] (A : Matrix I I ℂ) := A * Aᴴ
def mass (z : CPair) (i : E) : ℂ := ↑(‖z i‖ ^ 2)
def gammaRaw (z : CPair) := gram (contraction z)

lemma partner_inj : Function.Injective partner := by
  apply Function.LeftInverse.injective (g := partner)
  intro x
  simp [partner]

lemma mixed_gram (z : CPair) :
    gram (mixed z) = diagonal (fun i : Cross => mass z i.1) := by
  ext i j
  rw [gram, Matrix.mul_apply]
  by_cases e : i = j
  · subst j
    simp [mixed, ite_mul, mass, Complex.sq_norm]
    rcases i with ⟨i,k⟩
    fin_cases k <;> simp [signM,Complex.mul_conj]
  · have ne := mt (@partner_inj j i) (Ne.symm e)
    simp [mixed, ite_mul,e,ne]

theorem gram_blocks (z : CPair) :
    gammaRaw z = fromBlocks (gram (amplitudes z)) 0 0
      (diagonal (fun i : Cross => mass z i.1)) := by
  unfold gammaRaw contraction gram
  rw [fromBlocks_conjTranspose,fromBlocks_multiply]
  simp [← mixed_gram,gram]

theorem quartet_factor (z : CPair) :
    (gammaRaw z).charpoly = (gram (amplitudes z)).charpoly *
      (∏ i : E, (Polynomial.X - C (mass z i)))^4 := by
  rw [gram_blocks,charpoly_fromBlocks_zero₂₁,charpoly_diagonal,Fintype.prod_prod_type]
  simp [Finset.prod_pow]

theorem quartet_similarity (z : CPair) (U : Matrix Two Two ℂ) (h : Uᴴ * U = 1) :
    (U * gammaRaw z * Uᴴ).charpoly = (gram (amplitudes z)).charpoly *
      (∏ i : E, (Polynomial.X - C (mass z i)))^4 := by
  rw [charpoly_mul_comm,← Matrix.mul_assoc,h,one_mul,quartet_factor]

theorem scaled_factor (z : CPair) (s : ℂ) :
    (s • gammaRaw z).charpoly = (s • gram (amplitudes z)).charpoly *
      (∏ i : E, (Polynomial.X - C (s * mass z i)))^4 := by
  rw [gram_blocks,fromBlocks_smul,smul_zero,smul_zero,← diagonal_smul,
      charpoly_fromBlocks_zero₂₁,charpoly_diagonal,Fintype.prod_prod_type]
  simp [Finset.prod_pow]

theorem scaled_roots (z : CPair) (s : ℂ) :
    (s • gammaRaw z).charpoly.roots = (s • gram (amplitudes z)).charpoly.roots +
       4 • (Finset.univ.val.map fun i : E => s * mass z i) := by
  have hn := (charpoly_monic (s • gammaRaw z)).ne_zero
  rw [scaled_factor] at hn ⊢
  rw [roots_mul hn, roots_pow]
  congr 2
  convert roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i : E => s * mass z i) using 2

lemma count_quartets (p m : Multiset ℂ) :
    m.card ≤ ∑ t ∈ (p + 4 • m).toFinset, (p + 4 • m).count t / 4 := by
  have sub : m.toFinset ⊆ (p + 4 • m).toFinset := by
    intro t ht
    simp only [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_add,
      Multiset.count_nsmul] at ht ⊢
    omega
  calc
    m.card = ∑ t ∈ m.toFinset, m.count t := m.toFinset_sum_count_eq.symm
    _ ≤ ∑ t ∈ (p + 4 • m).toFinset, m.count t := Finset.sum_le_sum_of_subset sub
    _ ≤ _ := Finset.sum_le_sum fun t _ => by
      rw [Multiset.count_add,Multiset.count_nsmul]
      omega

def quartets (A : Matrix Two Two ℂ) :=
  ∑ t ∈ A.charpoly.roots.toFinset, A.charpoly.roots.count t / 4

theorem necessary (z : CPair) (s : ℂ) (U : Matrix Two Two ℂ) (h : Uᴴ * U = 1) :
    10 ≤ quartets (U * (s • gammaRaw z) * Uᴴ) := by
  unfold quartets
  rw [charpoly_mul_comm,← Matrix.mul_assoc,h,one_mul,scaled_roots]
  simpa only [Multiset.card_map, Finset.card_val,Finset.card_univ,Fintype.card_fin] using
    count_quartets (s • gram (amplitudes z)).charpoly.roots
      (Finset.univ.val.map fun i : E => s * mass z i)

end PairBox.Free
