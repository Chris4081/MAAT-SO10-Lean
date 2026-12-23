import ProjectionCompatibility.Zero
import ProjectionCompatibility.Operator
namespace FullPf
open Matrix Finset Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r h : ℕ}

theorem normal_model {d : Fin h → ℝ} (hd : ∀ i, 0 < d i)
    {V : Matrix M (Rows h) K} (hv : Vᴴ * V = 1) : Normal (model d V) d V := by
  refine ⟨hd,?_,?_,rfl⟩
  · intro i j
    change (Vᴴ * V) i j = _
    rw [hv,one_apply]
  · intro z hz i
    have hh := congrArg (fun y => Vᴴ *ᵥ y) hz
    simp only [factor,mulVec_mulVec,← Matrix.mul_assoc,hv,Matrix.one_mul,mulVec_zero] at hh
    have he : Vᵀ *ᵥ z = 0 := by
      apply Matrix.mulVec_injective_of_isUnit (standard_unit hd)
      rw [mulVec_zero,mulVec_mulVec];exact hh
    rw [dotProduct_comm]
    exact congrFun he i

omit [Fintype M] in
theorem zero_pair (d : Fin h → ℝ) (V : Matrix M (Rows h) K) (x y : M → K) :
    model (Fin.cons 0 d) (prepend x y V) = model d V := by
  rw [model_cons];simp [blade]

def oddV (K : Type*) [RCLike K] : Matrix (Option (Rows 3)) (Rows 3) K :=
  Matrix.of fun i j => if i = some j then 1 else 0

def strength (i : Fin 3) : ℝ := if i=0 then 3 else 1
def oddD (K : Type*) [RCLike K] := model strength (oddV K)

lemma oddNormal (K : Type*) [RCLike K] : Normal (oddD K) strength (oddV K) := by
  apply normal_model
  · intro i;unfold strength;split <;> norm_num
  · ext i j
    simp [mul_apply,oddV,one_apply,eq_comm]

lemma tie (K : Type*) [RCLike K] (i : Fin 3) (hi : i ≠ 0) : Selected (oddD K) 2 3 := by
  refine ⟨3,strength,oddV K,{0,i},1,oddNormal _,by simp [Ne.symm hi],⟨one_pos,?_,?_⟩,?_⟩
  · intro j _;unfold strength;split <;> norm_num
  · intro j hj; have h : j ≠ 0 := by aesop
    simp [strength,h]
  · simp [strength,Ne.symm hi]

theorem odd_case (K : Type*) [RCLike K] :
    Fintype.card (Option (Rows 3)) = 7 ∧
    (oddD K)ᵀ = -oddD K ∧ (oddD K).rank = 6 ∧ scale (oddD K) 2 = 3 ∧
    IsGreatest (gradSq (oddD K) '' level (oddD K) 2 (1/2)) (G 2 3 (1/2)) ∧
    IsLeast (distances (oddD K) 2 0 (3/4)) |T 2 3 0 - T 2 3 (3/4)| := by
  have hs := tie K 1 (by decide)
  have hr := (oddNormal K).rank
  have hd : (oddD K)ᵀ = -oddD K := model_skew _ _
  refine ⟨by simp,hd,hr,unique_product (by decide) (scale_spec hd (by decide) (by omega)) hs,
    maximum_selected (by decide) hs ?_,distance_selected (by decide) hs ?_ ?_⟩ <;>
      norm_num [Set.mem_Ioc,Set.mem_Icc,P]

theorem real_example : ∃ F : Matrix (Rows 2) (Option (Rows 3)) ℝ,
    mass F = 1 ∧ p (oddD ℝ) F = 1/2 ∧ gradSq (oddD ℝ) F = G 2 3 (1/2) := by
  obtain ⟨F,hF,he⟩ := (odd_case ℝ).2.2.2.2.1.1
  exact ⟨F,hF.1,hF.2,he⟩

theorem complex_example : ∃ F : Matrix (Rows 2) (Option (Rows 3)) ℂ,
    mass F = 1 ∧ p (oddD ℂ) F = 1/2 ∧ gradSq (oddD ℂ) F = G 2 3 (1/2) := by
  obtain ⟨F,hF,he⟩ := (odd_case ℂ).2.2.2.2.1.1
  exact ⟨F,hF.1,hF.2,he⟩
end
end FullPf
