import ProjectionCompatibility.Blocks
namespace FullPf
open Matrix Finset
noncomputable section
variable {K M I : Type*} [RCLike K] [Fintype M] [DecidableEq M] [DecidableEq I]

theorem complete_cols (V : Matrix M I K) (hv : Vᴴ * V = 1) (e : I ↪ M) :
    ∃ W : Matrix M M K, Wᴴ * W = 1 ∧ ∀ i j, W i (e j) = V i j := by
  classical
  let v : I → EuclideanSpace K M := fun i => WithLp.toLp 2 (V.col i)
  let f := Function.extend e v (fun _ => 0)
  have he (i) : f (e i) = v i := e.injective.extend_apply _ _ _
  have hon : Orthonormal K ((Set.range e).restrict f) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    change inner K (f (e i)) (f (e j)) = _
    rw [he,he,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    have hij : (⟨e i,Set.mem_range_self i⟩ : Set.range e) = ⟨e j,Set.mem_range_self j⟩ ↔ i=j :=
      Subtype.ext_iff.trans e.injective.eq_iff
    rw [if_congr hij rfl rfl]
    change (Vᴴ * V) i j = _
    rw [hv,one_apply]
  obtain ⟨b,hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let W : Matrix M M K := Matrix.of fun i j => b j i
  refine ⟨W,?_,?_⟩
  · ext i j
    have hh := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
    rw [one_apply]
    exact hh
  · intro i j
    change b (e j) i = _
    rw [hb _ (Set.mem_range_self j),he]; rfl

theorem norm_det {V : Matrix M M K} (hv : Vᴴ * V = 1) : ‖V.det‖ = 1 := by
  have hh := congrArg (fun A : Matrix M M K => ‖A.det‖) hv
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at hh
  nlinarith [norm_nonneg V.det]

variable {r h : ℕ}

omit [Fintype M] [DecidableEq M] in
lemma add_zero_pairs (e : Fin h ↪ Fin r) (V : Matrix M (Rows h) K) (W : Matrix M (Rows r) K)
    (he : ∀ i j b, W i (e j,b) = V i (j,b)) (d : Fin h → ℝ) :
    model (fun j => ∑ i, if e i = j then d i else 0) W = model d V := by
  have hh : edge (fun j => ((∑ i, if e i = j then d i else 0 : ℝ):K)) W =
      edge (fun j => (d j:K)) V := by
    ext a b
    simp only [edge,of_apply,RCLike.ofReal_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [he,ite_mul,apply_ite (fun x : ℝ => (x:K))]
  unfold model skew
  rw [hh]

theorem full_normal (D : Matrix (Rows r) (Rows r) K) (hs : Dᵀ = -D) :
    ∃ (d : Fin r → ℝ) (W : Matrix (Rows r) (Rows r) K),
    (∀ i, 0 ≤ d i) ∧ Wᴴ * W = 1 ∧ D = model d W ∧ Wᴴ * D * Wᴴᵀ = blocks d := by
  obtain ⟨h,d,V,hn⟩ := youla D hs
  have hl : h ≤ r := by
    have hm := rank_le_card_width D
    rw [hn.rank] at hm
    simp [Rows] at hm
    omega
  let e := Fin.castLEEmb hl
  obtain ⟨W,hw,he⟩ := complete_cols V hn.orth (e.prodMap (Function.Embedding.refl Bool))
  let a := fun j => ∑ i, if e i = j then d i else 0
  have hd : D = model a W :=
    hn.eq.trans (add_zero_pairs e V W (fun i j b => he i (j,b)) d).symm
  refine ⟨a,W,?_,hw,hd,?_⟩
  · intro j
    apply sum_nonneg
    intro i _
    split
    · exact (hn.pos i).le
    · exact le_rfl
  · rw [hd,factor,← Matrix.mul_assoc,← Matrix.mul_assoc,hw,Matrix.one_mul,
      Matrix.mul_assoc,← transpose_mul,hw,transpose_one,Matrix.mul_one]
end
end FullPf
