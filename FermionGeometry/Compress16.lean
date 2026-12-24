import FermionGeometry.Density16
/-! Passage from alternating ordered amplitudes back to the 210 blade coordinates. -/
noncomputable section
namespace Purity16
open Finset Equiv Function
set_option maxHeartbeats 4200000

def compress (ψ : State) : Fin 210 → ℂ :=
  fun i => (Real.sqrt 24 : ℂ) * ψ (labels (numbering i))

theorem compress_tensor (x : Fin 210 → ℂ) : compress (tensor (load x)) = x := by
  funext i
  have hn : (Real.sqrt 24 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  rw [compress,sorted_amplitude,mul_div_cancel₀ _ hn]

theorem tensor_compress (ψ : State) (h : Alternating ψ) :
    tensor (load (compress ψ)) = ψ := by
  have hn : (Real.sqrt 24 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  funext x
  by_cases hx : Injective x
  · have representation : ∃ (i : Fin 210) (σ : Perm I), x = labels (numbering i) ∘ σ := by
      let S : Blade := ⟨supp x,(supp_card x).mpr hx⟩
      let i := numbering.symm S
      have es : supp (labels (numbering i)) = supp x := by
        rw [supp_labels,show numbering i = S from numbering.apply_symm_apply S]
      have lift (j : I) : ∃ k, labels (numbering i) k = x j := by
        have hj : x j ∈ supp (labels (numbering i)) := by
          rw [es]
          exact mem_image_of_mem x (mem_univ _)
        obtain ⟨k,_,hk⟩ := mem_image.mp hj
        exact ⟨k,hk⟩
      choose p hp using lift
      have hp' : Injective p := fun a b he => hx (by rw [← hp,← hp b,he])
      exact ⟨i,Equiv.ofBijective p ⟨hp',Finite.injective_iff_surjective.mp hp'⟩,(funext hp).symm⟩
    obtain ⟨i,σ,e⟩ := representation
    rw [e,tensor_alt _ _ _,h _ _,sorted_amplitude,compress,mul_div_cancel_left₀ _ hn]
  · rw [repeated_zero (tensor_alt _) hx,repeated_zero h hx]

theorem compress_norm (ψ : State) (h : Alternating ψ) :
    ∑ i, ‖compress ψ i‖^2 = ∑ x, ‖ψ x‖^2 := by
  have e := tensor_norm _ (load_grade (compress ψ))
  rw [tensor_compress ψ h,load_norm] at e
  exact e.symm

end Purity16
