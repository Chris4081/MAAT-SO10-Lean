import ProjectionCompatibility.Peel
import ProjectionCompatibility.Mixture
/-! Unitary skew congruence over ℝ or ℂ with implicit zero complement. -/
namespace FullPf
open Matrix
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {h : ℕ}

structure Normal (D : Matrix M M K) (d : Fin h → ℝ) (V : Matrix M (Rows h) K) : Prop where
  pos : ∀ i, 0 < d i
  onCols : ∀ i j, star (V.col i) ⬝ᵥ V.col j = if i=j then 1 else 0
  ker : ∀ z, D *ᵥ z = 0 → ∀ i, z ⬝ᵥ V.col i = 0
  eq : D = model d V

def prepend (x y : M → K) (V : Matrix M (Rows h) K) : Matrix M (Rows (h+1)) K :=
  Matrix.of fun i j => Fin.cases (if j.2 then y i else x i)
    (fun k => V i (k,j.2)) j.1

variable {D : Matrix M M K} {x y : M → K} {a : ℝ} {d : Fin h → ℝ}
    {V : Matrix M (Rows h) K}

omit [Fintype M] in
lemma model_cons (x y : M → K) (a : ℝ) (d : Fin h → ℝ) (V : Matrix M (Rows h) K) :
    model (Fin.cons a d) (prepend x y V) = blade a x y + model d V := by
  ext i j
  simp [model,skew,edge,prepend,blade,vecMulVec_apply,Fin.sum_univ_succ]
  rw [RCLike.real_smul_eq_coe_mul]
  ring

theorem join (hD : Dᵀ = -D) (ha : Axis D a x y) (hn : Normal (rest D a x y) d V) :
    Normal D (Fin.cons a d) (prepend x y V) := by
  have hx := hn.ker _ ha.left_rest
  have hy := hn.ker _ ha.right_rest
  have h0 : (prepend x y V).col (0,false) = x := rfl
  have h1 : (prepend x y V).col (0,true) = y := rfl
  have ht (i : Fin h) (b : Bool) : (prepend x y V).col (i.succ,b) = V.col (i,b) := rfl
  constructor
  · intro j; cases j using Fin.cases
    · exact ha.pos
    · exact hn.pos _
  · rintro ⟨i,b⟩ ⟨j,c⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · cases b <;> cases c <;> simp [h0,h1,ha.xx,ha.xy,ha.yx,ha.yy]
    · rename_i k; cases b <;> simp [h0,h1,ht,hx,hy,(Fin.succ_ne_zero k).symm]
    · rw [star_dotProduct]
      cases c <;> simp [h0,h1,ht,hx,hy]
    · simp [ht,hn.onCols]
  · intro z hz i
    obtain ⟨hxx,hyy⟩ := ha.orthogonal hD hz
    obtain ⟨j,b⟩ := i
    cases j using Fin.cases
    · cases b <;> simp [h0,h1,hxx,hyy]
    · rw [ht]; exact hn.ker _ (ha.kernel hD hz) _
  · rw [model_cons,← hn.eq,rest]
    abel

theorem youla (D : Matrix M M K) (hD : Dᵀ = -D) :
    ∃ (h : ℕ) (d : Fin h → ℝ) (V : Matrix M (Rows h) K), Normal D d V := by
  by_cases hz : D = 0
  · subst D
    refine ⟨0,fun _ => 0,0,?_,?_,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i.1
    · intro _ _ i; exact Fin.elim0 i.1
    · ext i j; simp [model,skew,edge]
  obtain ⟨a,x,y,ha⟩ := axis hD hz
  obtain ⟨n,d,V,hn⟩ := youla (rest D a x y) (skew_rest hD a x y)
  exact ⟨n+1,_,_,join hD ha hn⟩
termination_by D.rank
decreasing_by exact ha.decrease hD

theorem Normal.orth (hN : Normal D d V) : Vᴴ * V = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact hN.onCols _ _

def blocks (d : Fin h → ℝ) : Matrix (Rows h) (Rows h) K :=
  model d 1

omit [Fintype M] in
theorem factor (d : Fin h → ℝ) (V : Matrix M (Rows h) K) :
    model d V = V * blocks (K:=K) d * Vᵀ := by
  unfold blocks model
  rw [pullback,Matrix.mul_one]

theorem Normal.size (hN : Normal D d V) : D.rank ≤ 2*h := by
  rw [hN.eq,factor]
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_left _ _).trans
  simpa [Rows,Nat.mul_comm] using rank_le_card_width V

theorem Normal.embed (hN : Normal D d V) : Vᴴ * D * Vᴴᵀ = blocks d := by
  rw [hN.eq,factor,← Matrix.mul_assoc,← Matrix.mul_assoc,hN.orth,Matrix.one_mul,
    Matrix.mul_assoc,← transpose_mul,hN.orth,transpose_one,Matrix.mul_one]

end
end FullPf
