import BFProj.Packet

/-! The projected C-square written as an inner alternating volume.
A common unitary change of the four inner orbitals preserves its modulus. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (phase block row_block)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6200000

def form (v : Ext) : Ext →ₗ[ℂ] Ext →ₗ[ℂ] ℂ where
  toFun x := {
    toFun y := ⟪v,PairAxis.mul2 x y⟫_ℂ
    map_add' y z := by
      simp only [PairAxis.mul2,map_add,Finset.sum_add_distrib,smul_add,inner_add_right]
    map_smul' c y := by
      simp only [PairAxis.mul2,map_smul,← Finset.smul_sum, RingHom.id_apply]
      rw [smul_comm,inner_smul_right]
      rfl }
  map_add' x y := by
    ext z : 1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,PairAxis.mul2,
      map_add]
    simp only [show ∀ u v : Out, create (u+v) = create u + create v from
      fun u v => (Fock16.C.map_add u v),LinearMap.add_apply,map_add,
      Finset.sum_add_distrib,smul_add,inner_add_right]
  map_smul' c x := by
    ext z : 1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,PairAxis.mul2,
      map_smul, RingHom.id_apply]
    simp only [show ∀ u : Out, create (c • u) = c • create u from fun u => Fock16.C.map_smul c u,
      LinearMap.smul_apply,map_smul,← Finset.smul_sum]
    rw [smul_comm,inner_smul_right]
    rfl

theorem form_apply (v x y : Ext) : form v x y = ⟪v,PairAxis.mul2 x y⟫_ℂ := rfl

theorem volume_eq (X : X10) (v : Ext) :
    ⟪v,PairAxis.cc X⟫_ℂ =
      CF16.volume (form v) (Blocks16.C X) (Blocks16.C X) basis := by
  let f (s : Face4) := -phase s * form v (row (block X 2) s) (row (block X 2) sᶜ)
  have ex : ⟪v,PairAxis.cc X⟫_ℂ = ∑ s, f s := by
    simp only [PairAxis.cc,inner_sum,inner_smul_right,f,form_apply]
  have sub : ∑ s, f s = ∑ s ∈ Finset.univ.filter (fun s : Face4 => 4-s.card=2), f s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : 4 - s.card = 2
    · rw [if_pos h]
    · rw [if_neg h]
      simp only [f,row_block,if_neg h,map_zero,LinearMap.zero_apply,mul_zero]
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=2) =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  have p (i j : Fin 4) (h : i < j) : -phase ({i,j} : Face4) =
      -((-1:ℂ)^i.val * (-1:ℂ)^j.val) := by
    have d (k : Fin 4) : sg k (Finset.univ : Face4) = (-1:ℂ)^k.val := by
      fin_cases k <;> simp only [sg,show (Finset.univ : Face4) = {0,1,2,3} by decide] <;>
        simp (config := {decide := true})
    simp [phase,h.ne,d]
  rw [ex,sub,filter]
  simp only [Finset.sum_insert (by decide : ({0,1}:Face4) ∉ ({{0,2},{0,3},{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({0,2}:Face4) ∉ ({{0,3},{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({0,3}:Face4) ∉ ({{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({1,2}:Face4) ∉ ({{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({1,3}:Face4) ∉ ({{2,3}}:Finset Face4)),
    Finset.sum_singleton,f,CF16.volume,basis,Blocks16.C_apply]
  simp only [show ({0,1} : Face4)ᶜ = {2,3} by decide,show ({0,2} : Face4)ᶜ = {1,3} by decide,
    show ({0,3} : Face4)ᶜ = {1,2} by decide,show ({1,2} : Face4)ᶜ = {0,3} by decide,
    show ({1,3} : Face4)ᶜ = {0,2} by decide,show ({2,3} : Face4)ᶜ = {0,1} by decide,
    row_block,p 0 1 (by decide),p 0 2 (by decide),p 0 3 (by decide),p 1 2 (by decide),
    p 1 3 (by decide),p 2 3 (by decide)]
  norm_num (config := {decide := true})
  ring

theorem rotated_grade (X : X10) (hx : grade 4 X) (u w : Inn) :
    grade 2 (Blocks16.C X u w) := by
  have h (i j : Fin 4) : grade 2 (Blocks16.C X (basis i) (basis j)) := by
    rw [basis,Blocks16.C_apply]
    by_cases he : i = j
    · subst j
      simp [grade]
    have g : grade 2 (row X {i,j}) := by simpa [he] using grade_row hx {i,j}
    intro s ne
    split
    · exact g s ne
    split <;> simp [g s ne]
  intro s ne
  conv_lhs => rw [← basis.sum_repr u,← basis.sum_repr w]
  simp only [map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,eval_sum,
    PiLp.smul_apply,show ∀ i j, Blocks16.C X (basis i) (basis j) s = 0 from fun i j => h i j s ne,
    smul_zero, Finset.sum_const_zero]

#print axioms volume_eq
#print axioms rotated_grade
end BFProj
