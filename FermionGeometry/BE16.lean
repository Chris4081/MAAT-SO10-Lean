import FermionGeometry.Fields16
import FermionGeometry.DeleteSigns16
import FermionGeometry.Factor16
import FermionGeometry.VTest16
noncomputable section
namespace BE16
open Fields16 Fock16 Slices16 DeletionFock16 Factor16 Holes16
set_option maxHeartbeats 4200000

theorem swap (u : Out) (i : Fin 6) (X : Ext) :
    create u (put i X) = -put i (create u X) := by
  simpa only [create_axis] using Fock16.skew u (axis i) X

theorem withE (P X : X10) (j : Fin 6) :
    pair P (put (last j) (block X 4)) = pair (row P Finset.univ) (put j (outer X)) := by
  rw [factor,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · have ph : phase (Finset.univ : Face4) = 1 := by
      simp only [phase,sg,show (Finset.univ : Face4) = {0,1,2,3} by decide]
      simp (config := {decide := true})
    rw [ph,one_mul,Finset.compl_univ,row_put_out,row_block]
    simp [outer]
  · intro s _ h
    have ne : 4-sᶜ.card ≠ 4 := by
      have g : (sᶜ : Face4) ≠ ∅ := by simpa using h
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr g)
      omega
    rw [row_put_out,row_block,if_neg ne]
    simp

theorem b_row {X : X10} (hx : grade 4 X) (i : Fin 4) :
    row (put (first i) (block X 1)) Finset.univ = create (bvec X i) vac := by
  have eq : (Finset.univ : Face4).erase i = {i}ᶜ := by ext j; simp
  have sg0 : sg i Finset.univ = (-1:ℂ)^i.val := by
    fin_cases i <;> simp only [sg,show (Finset.univ : Face4) = {0,1,2,3} by decide] <;>
      simp (config := {decide := true})
  rw [row_put_in,if_pos (Finset.mem_univ _),eq,row_block,if_pos (by simp [Finset.card_compl]),
      sg0,vector hx,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

theorem be {X : X10} (hx : grade 4 X) (i : Fin 4) (j : Fin 6) :
    both X 1 4 (first i) (last j) = -2 * Phi16.vol (put j (create (bvec X i) (outer X))) := by
  rw [both_eq,term,withE,b_row hx,pair_create,pvac,swap,map_neg]
  ring

theorem physical {X : X10} (hx : grade 4 X) (J : Inn →ₗ[ℂ] Out) :
    VTest16.proj J (fun i j => both X 1 4 (first i) (last j)) =
      Cost16.r (fun i => J (basis i)) (bvec X) (outer X) := by
  have t : ∑ i, ∑ j, J (basis i) j * both X 1 4 (first i) (last j) =
      (-2:ℂ) * Phi16.phi (fun i => J (basis i)) (bvec X) (outer X) := by
    unfold Phi16.phi
    rw [LinearMap.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ * Phi16.vol (create (J (basis i)) _)
    conv_rhs => rw [create,LinearMap.sum_apply,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [be hx,LinearMap.smul_apply,map_smul,smul_eq_mul]
    ring
  unfold VTest16.proj Cost16.r
  rw [show VTest16.B = basis from rfl,t]
  simp

theorem ae {X : X10} (hx : grade 4 X) (i j : Fin 6) :
    both X 0 4 (last i) (last j) =
      2 * amp X * Phi16.vol (put i (put j (outer X))) := by
  rw [both_eq,term,withE,row_put_out,row_block,if_pos (by simp),scalar hx]
  simp only [Finset.card_univ,Fintype.card_fin,map_smul,LinearMap.smul_apply,
    smul_eq_mul,pair_put,pvac]
  ring

end BE16
