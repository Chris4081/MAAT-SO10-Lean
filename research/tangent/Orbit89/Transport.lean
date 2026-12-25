import Orbit89.Variable
import Orbit89.Action
import Orbit89.Reference

/- Distances are transported through the full fourfold tensor action.
   Recovering the amplitude in sector zero costs at most 3 in norm. -/
noncomputable section
namespace Orbit89
open Purity16 CPair YangOrbit Fock16 Finset
set_option maxHeartbeats 4200000

theorem transported_norm (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (x y : Space) (hx : grade 4 x) (hy : grade 4 y)
    (eq : Unitary16.act U (tensor x) = tensor y) :
    ‖y‖^2 = ‖x‖^2 := by
  rw [← tensor_norm y hy,← eq,Unitary16.norm_eq U hu,tensor_norm x hx]

theorem transported_diff (U : Orbit16.Matrix10) (hu : Unitary16.Unitary U)
    (x y a b : Space) (hx : grade 4 x) (hy : grade 4 y) (ha : grade 4 a) (hb : grade 4 b)
    (eq : Unitary16.act U (tensor x) = tensor y)
    (eq' : Unitary16.act U (tensor a) = tensor b) :
    ‖y-b‖^2 = ‖x-a‖^2 := by
  have sub : ∀ X Y : Space, tensor (X-Y) = tensor X - tensor Y := by
    intro X Y
    funext j
    rw [Pi.sub_apply,tensor,tensor,tensor,PiLp.sub_apply,mul_sub,sub_div]
  apply transported_norm U hu
  · intro s ne
    rw [PiLp.sub_apply,hx _ ne,ha _ ne,sub_zero]
  · intro s ne
    rw [PiLp.sub_apply,hy _ ne,hb _ ne,sub_zero]
  · rw [sub,sub,← eq,← eq']
    funext j
    simp only [Unitary16.act,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem transport (x : Paper16.Input) (w : CPair.Form) (hw : CPair.Alt w)
    (cross : ∀ i j : Purity16.Orb, i.val < 4 → 4 ≤ j.val → w i j = 0) (z : ℂ) :
    ∃ (U : Orbit16.Matrix10) (d : Fin 5 → ℝ), Unitary16.Unitary U ∧
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i ^ 2) = CPair.wt w ∧ CPair.Alt (weighted d) ∧
      ‖shrink (load (Cut16.move U x)) - z • make (weighted d) (make (weighted d) vac)‖^2 =
        ‖shrink (load x) - z • make w (make w vac)‖^2 ∧
      ‖make (weighted d) (make (weighted d) vac)‖^2 = ‖make w (make w vac)‖^2 := by
  obtain ⟨U,d,hu,r,block,nn,total,alt⟩ := variable_rotate w hw cross
  have rot (c : ℂ) : Unitary16.act U (tensor (c • make w (make w vac))) =
      tensor (c • make (weighted d) (make (weighted d) vac)) := by
    rw [covariant U w hw c (by rw [r];exact alt),r]
  refine ⟨U,d,hu,nn,total,alt,?_,?_⟩
  · apply transported_diff U hu _ _ _ _ (shrink_grade (load_grade _))
      (shrink_grade (load_grade _)) (square_grade w z) (square_grade (weighted d) z) _ (rot z)
    let y := Purity16.read (shrink (load x))
    have hy : load y = shrink (load x) := load_read _ (shrink_grade (load_grade _))
    rw [← move_shrink U hu block x y hy,Cut16.transform,hy]
  · simpa only [one_smul] using transported_norm U hu _ _ (square_grade w 1)
      (square_grade (weighted d) 1) (rot 1)

theorem shrink_inverse_lipschitz (x y : Space) :
    ‖x-y‖^2 ≤ 9 * ‖shrink x - shrink y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro s _
  rw [PiLp.sub_apply,PiLp.sub_apply,shrink_apply,shrink_apply]
  split
  · rw [← sub_div,norm_div]
    norm_num
    linarith
  · linarith only [sq_nonneg ‖x s - y s‖]

theorem unshrink (x : Paper16.Input) (a : ℂ) :
    ∃ c : ℂ, ‖load x - c • load starState‖^2 ≤ 9 * ‖shrink (load x) - YangOrbit.representative a‖^2 := by
  let k := (Real.sqrt (1/18) : ℂ)
  have kn : k ≠ 0 := by
    unfold k
    exact_mod_cast (show Real.sqrt (1/18) ≠ 0 by positivity)
  have e : shrink ((a/k) • load starState) = YangOrbit.representative a := by
    rw [shrink_smul,star_shrink]
    ext s : 1
    change a/k * (if s ∈ YangOrbit.blades then k else 0) =
      (if s ∈ YangOrbit.blades then a else 0)
    split
    · exact div_mul_cancel₀ _ kn
    · rw [mul_zero]
  refine ⟨a/k,?_⟩
  rw [← e]
  exact shrink_inverse_lipschitz _ _

end Orbit89
#check Orbit89.transported_norm
#print axioms Orbit89.transported_norm
#check Orbit89.transported_diff
#print axioms Orbit89.transported_diff
#check Orbit89.transport
#print axioms Orbit89.transport
#check Orbit89.shrink_inverse_lipschitz
#print axioms Orbit89.shrink_inverse_lipschitz
#check Orbit89.unshrink
#print axioms Orbit89.unshrink
