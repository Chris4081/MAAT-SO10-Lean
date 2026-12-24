import Affine.Shape
import Global.Standard
import Global.Youla
import Global.Slater

/- Paper I, Theorem 1 on unrestricted complex amplitudes. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16
set_option maxHeartbeats 3200000

theorem yang_iff (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    (P₁ x = 1/10 ∧ P₂ x = 1/12) ↔ YangOrbit.Yang x := by
  refine ⟨?_,YangOrbit.endpoint x unit⟩
  intro h
  have n := (load_norm x).trans unit
  have w : wt (coeff (load x)) = 9/5 := by
    rw [weight,fock_purity _ (load_grade x) n]
    change 2-32*P₁ x+36*P₂ x = _
    rw [h.1,h.2];norm_num
  obtain ⟨B,hb,gram,rep⟩ := square_shape _ (load_grade x) n w
  obtain ⟨U,z,hu,hz⟩ := YangOrbit.canonical x B hb gram rep
  obtain ⟨a,ha,ea⟩ := YangOrbit.standard _ ((Cut16.norm_preserved U hu x).trans unit) z hz
  exact ⟨U,a,hu,ha,ea⟩

theorem classification (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    36*P₂ x ≤ 1+20*P₁ x ∧
    (36*P₂ x = 1+20*P₁ x ↔ Slater.SlaterOrbit x ∨ YangOrbit.Yang x) := by
  refine ⟨affine x unit,?_,?_⟩
  · intro h
    rcases endpoints x unit h with a|a
    · exact Or.inl ((Slater.orbit_iff x unit).mp a.1)
    · exact Or.inr ((yang_iff x unit).mp a)
  · rintro (s|y)
    · rw [(Slater.orbit_iff x unit).mpr s,Slater.two_body x unit s];norm_num
    · obtain ⟨p,q⟩ := YangOrbit.endpoint x unit y
      rw [p,q];norm_num

#print axioms yang_iff
#print axioms classification
end CPair
