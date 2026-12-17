import MAATSO10.Upper
/-! Multiplicities of the real O(10) invariants by degree. -/
namespace MAAT

def weight7 : Fin 7 → ℕ := ![0,2,4,4,4,4,3]

theorem basic_weight (i : Fin 7) (t : ℝ) (x : Four) :
    basic7 i (t • x) = t ^ weight7 i * basic7 i x := by
  fin_cases i <;>
    simp [weight7,basic7,N_scale,C_scale,P_scale,quart_D.smul,quart_Z.smul]
  ring

def HomO (n : ℕ) (f : Four → ℝ) : Prop :=
  DegreeLE 4 f ∧ OInvariant f ∧ ∀ t : ℝ, ∀ x : Four, f (t • x) = t^n * f x

theorem basic_homogeneous (i : Fin 7) : HomO (weight7 i) (basic7 i) :=
  ⟨(basic_invariant i).1,(basic_invariant i).2,basic_weight i⟩

theorem graded_basis (n : ℕ) (f : Four → ℝ) (hf : HomO n f) :
    ∃! c : Fin 7 → ℝ, (∀ i, weight7 i ≠ n → c i = 0) ∧
      ∀ x, f x = ∑ i, c i * basic7 i x := by
  obtain ⟨a,b,c,d,p,z,w,h⟩ := invariant_span f hf.1 (o_to_so hf.2.1)
  let u : Fin 7 → ℝ := ![a,b,c,d,p,z,w]
  have hu (x : Four) : f x = ∑ i, u i * basic7 i x := by
    have hu := h x
    rw [average,← S9_action,hf.2.1 _ S9_sq] at hu
    rw [basic_expansion]
    change f x = expansion a b c d p z w x
    linarith
  refine ⟨u,⟨?_,hu⟩,?_⟩
  · have hh (i : Fin 7) : ((2:ℝ)^weight7 i - 2^n) * u i = 0 := by
      apply rank_lower (fun i => ((2:ℝ)^weight7 i - 2^n) * u i) _ i
      intro x
      have he := hf.2.2 2 x
      rw [hu,hu,Finset.mul_sum] at he
      simp only [basic_weight] at he
      rw [← sub_eq_zero,← Finset.sum_sub_distrib] at he
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
      ring
    intro i hi
    exact (mul_eq_zero.mp (hh i)).resolve_left
      (sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne hi))
  · intro v hv
    funext i
    apply sub_eq_zero.mp
    apply rank_lower (fun j => v j - u j) _ i
    intro x
    simp only [sub_mul,Finset.sum_sub_distrib,← hv.2,← hu,sub_self]

theorem graded_count : ∀ n : Fin 5,
    (Finset.univ.filter fun i => weight7 i = n.val).card = ![1,0,1,1,4] n := by
  decide +kernel
end MAAT
