import Orbit89.Stability

/- The two estimates may use different rotations. Choose the larger of the two
   overlaps before taking the orbital fourth root. No maximum assumption. -/
noncomputable section
namespace Better
open Paper16 Purity16 Orbit16 Orbit89
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def overlap (x : Input) : ℝ := ‖⟪load starState,load x⟫_ℂ‖

theorem projection (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (c : ℂ) :
    1-overlap x^2 ≤ ‖load x - c • load starState‖^2 := by
  let u := load x
  let v := load starState
  have hv : ‖v‖^2 = 1 := (load_norm starState).trans star_data.1.1
  have hu : ‖u‖^2 = 1 := (load_norm x).trans n
  have h : RCLike.re ⟪u,c • v⟫_ℂ ≤ ‖c‖*overlap x := by
    apply le_trans (Complex.re_le_norm _)
    rw [inner_smul_right,norm_mul,← inner_conj_symm u v,RCLike.norm_conj]
    exact le_rfl
  change _ ≤ ‖u - c • v‖^2
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,mul_pow,hu,hv]
  linarith only [h,sq_nonneg (‖c‖-overlap x)]

theorem align (x : Input) (n : ∑ i, ‖x i‖^2 = 1) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) = 2*(1-overlap x) := by
  let u := load x
  let v := load starState
  have hv : ‖v‖^2 = 1 := (load_norm starState).trans star_data.1.1
  have hu : ‖u‖^2 = 1 := (load_norm x).trans n
  obtain ⟨a,ha,e⟩ := best_phase ⟪v,u⟫_ℂ
  have f : RCLike.re ⟪v,a • u⟫_ℂ = overlap x := by
    rw [inner_smul_right,e]
    exact Complex.ofReal_re _
  obtain ⟨U,hU,r⟩ := move_phase x a ha
  refine ⟨U,hU,?_⟩
  rw [coord_difference,r,load_smul]
  change ‖a • u - v‖^2 = _
  rw [norm_sub_rev (a • u),norm_sub_sq (𝕜:=ℂ),f,norm_smul,mul_pow,hu,hv,ha]
  ring

theorem choose (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    (U V : Matrix10) (hu : Unitary16.Unitary U) (hv : Unitary16.Unitary V) (c : ℂ) :
    ∃ (W : Matrix10) (s : ℝ), Unitary16.Unitary W ∧
      0 ≤ s ∧ s ≤ 1 ∧ overlap (Cut16.move V x) ≤ s ∧
      1-s^2 ≤ ‖load (Cut16.move U x) - c • load starState‖^2 ∧
      (∑ i, ‖Cut16.move W x i - starState i‖^2) = 2*(1-s) := by
  obtain ⟨A,hA,h₁,h₂⟩ : ∃ A : Matrix10, Unitary16.Unitary A ∧
      overlap (Cut16.move U x) ≤ overlap (Cut16.move A x) ∧
      overlap (Cut16.move V x) ≤ overlap (Cut16.move A x) := by
    rcases le_total (overlap (Cut16.move U x)) (overlap (Cut16.move V x)) with h|h
    · exact ⟨V,hv,h,le_rfl⟩
    · exact ⟨U,hu,le_rfl,h⟩
  obtain ⟨B,hB,e⟩ := align _ ((Cut16.norm_preserved A hA x).trans n)
  have z : 0 ≤ ∑ i, ‖Cut16.move B (Cut16.move A x) i - starState i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨comp B A,overlap (Cut16.move A x),comp_unitary _ _ hB hA,norm_nonneg _,by linarith only [z,e],h₂,?_,?_⟩
  · exact (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) 1).trans
      (projection _ ((Cut16.norm_preserved U hu x).trans n) c)
  · rw [move_comp,e]

end Better
#check Better.projection
#print axioms Better.projection
#check Better.align
#print axioms Better.align
#check Better.choose
#print axioms Better.choose
