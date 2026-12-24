import FermionGeometry.Holes16
noncomputable section
namespace Phi16
open Fock16 Holes16 CF16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

def vol : Ext →ₗ[ℂ] ℂ := PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Finset (Fin 6) => ℂ) Finset.univ
def phi (J B : Fin 4 → Out) : Ext →ₗ[ℂ] ℂ :=
  ∑ i, vol.comp ((create (J i)).comp (create (B i)))
def bmass (B : Fin 4 → Out) := ∑ i, ‖B i‖^2

theorem vcap (X : Ext) : ‖vol X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq X]
  exact Finset.single_le_sum (f:=fun i => ‖X i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (Finset.univ : Finset (Fin 6)))

theorem plain (J B : Fin 4 → Out) (X : Ext) :
    ‖phi J B X‖^2 ≤ bmass J * ∑ i, ‖create (B i) X‖^2 := by
  have t : ‖phi J B X‖ ≤ ∑ i, ‖J i‖ * ‖create (B i) X‖ := by
    rw [phi,LinearMap.sum_apply]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => (vcap _).trans (Fock16.bound _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem interchange (J B : Fin 4 → Out) (X : Ext) :
    phi J B X = -phi B J (part 4 X) := by
  simp only [phi,LinearMap.sum_apply,LinearMap.comp_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (x : Ext) : vol (part (5+1) x) = vol x := by
    change (if (Finset.univ : Finset (Fin 6)).card = 5+1 then x Finset.univ else 0) = _
    rw [if_pos (by simp)]
    rfl
  rw [← h,part_c,show (5:ℕ) = 4+1 from rfl,part_c,Fock16.skew,map_neg]

theorem cap (J B : Fin 4 → Out) {L : ℝ} (ln : 0 ≤ L)
    (spec : ∀ X : Ext, grade 4 X → ∑ i, ‖create (J i) X‖^2 ≤ L * ‖X‖^2) (X : Ext) :
    ‖phi J B X‖^2 ≤ L*bmass B * ‖X‖^2 := by
  rw [interchange,norm_neg]
  have nb : 0 ≤ bmass B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g := (spec _ (grade_part 4 X)).trans (mul_le_mul_of_nonneg_left (norm_part 4 X) ln)
  exact (plain B J _).trans ((mul_le_mul_of_nonneg_left g nb).trans_eq (by ring))

theorem both (J B : Fin 4 → Out) (H : Ext) (hH : ‖H‖=1) (hj : bmass J=1) :
    ‖phi J B H‖^2 + ∑ i, ‖lower (B i) H‖^2 ≤ bmass B := by
  have q := plain J B H
  rw [hj,one_mul] at q
  refine (add_le_add_right q _).trans_eq ?_
  unfold bmass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pyth,hH,one_pow,mul_one]

end Phi16
