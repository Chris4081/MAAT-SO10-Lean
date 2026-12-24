import FermionGeometry.VTest16
import FermionGeometry.Blocks16
import FermionGeometry.CFFock16
import FermionGeometry.Enum16
import FermionGeometry.DeleteSigns16
noncomputable section
namespace ZRows16
open Slices16 Fock16 DeletionFock16 Factor16 VTest16
set_option maxHeartbeats 8500000
set_option maxRecDepth 7000
abbrev Probe := VTest16.U →ₗ[ℂ] VTest16.Out
def atom (X : Slices16.Field) (j : Fin 6) (p q r : Fin 4) :=
  pair (put j (row X {p})) (row X {q,r})

theorem entry0 (X : Slices16.Field) (j : Fin 6) :
    both X 2 3 (first 0) (last j) =
      2 * (-atom X j 1 2 3 + atom X j 2 1 3 - atom X j 3 1 2) := by
  rw [both_rev,term,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,row_put_out,row_block,sg,atom,pair_put]
  ring

theorem entry1 (X : Slices16.Field) (j : Fin 6) :
    both X 2 3 (first 1) (last j) =
      2 * (atom X j 0 2 3 - atom X j 2 0 3 + atom X j 3 0 2) := by
  rw [both_rev,term,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,row_put_out,row_block,sg,atom,pair_put]
  ring

theorem entry2 (X : Slices16.Field) (j : Fin 6) :
    both X 2 3 (first 2) (last j) =
      2 * (-atom X j 0 1 3 + atom X j 1 0 3 - atom X j 3 0 1) := by
  rw [both_rev,term,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,row_put_out,row_block,sg,atom,pair_put]
  ring

theorem entry3 (X : Slices16.Field) (j : Fin 6) :
    both X 2 3 (first 3) (last j) =
      2 * (atom X j 0 1 2 - atom X j 1 0 2 + atom X j 2 0 1) := by
  rw [both_rev,term,factor,Enum16.sum]
  simp (config := {decide := true}) [row_put_in,row_put_out,row_block,sg,atom,pair_put]
  ring

theorem contraction (X : Slices16.Field) (J : Probe) (i p q r : Fin 4) :
    (∑ j, J (B i) j * atom X j p q r) =
      pair (create (J (B i)) (row X {p})) (row X {q,r}) := by
  simp only [atom,create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul]

theorem projection (X : Slices16.Field) (J : Probe) :
    proj J (fun i j => coeff X (first i) (last j)) =
      proj J (fun i j => both X 1 4 (first i) (last j)) +
      proj J (fun i j => both X 2 3 (first i) (last j)) := by
  simp only [proj,out_v,mul_add,Finset.sum_add_distrib,Complex.add_re]

theorem projection_scaled (X : Slices16.Field) (J : Probe) :
    proj J (fun i j => coeff (scaled first X) (first i) (last j)) =
      0.312*proj J (fun i j => both X 1 4 (first i) (last j)) +
      0.897*proj J (fun i j => both X 2 3 (first i) (last j)) := by
  simp only [proj,scaled_v,mul_add,Finset.sum_add_distrib,Complex.add_re]
  simp only [show (0.312:ℂ)=↑(0.312:ℝ) by norm_num,
    show (0.897:ℂ)=↑(0.897:ℝ) by norm_num,
    mul_left_comm _ (↑(0.312:ℝ):ℂ),mul_left_comm _ (↑(0.897:ℝ):ℂ),← Finset.mul_sum,
    Complex.re_ofReal_mul]

theorem form (X : Slices16.Field) (J : Probe) (i p q r : Fin 4) (hlt : q<r) :
    pair (CF16.jf Fock16.C J (Blocks16.F X) (B i) (B p)) (Blocks16.C X (B q) (B r)) =
      (∑ j, J (B i) j * atom X j p q r) - (∑ j, J (B p) j * atom X j i q r) := by
  change pair (create (J (B i)) (Blocks16.F X (B p)) -
               create (J (B p)) (Blocks16.F X (B i))) (Blocks16.C X (B q) (B r)) = _
  rw [map_sub,LinearMap.sub_apply,Blocks16.C_apply,if_pos hlt,Blocks16.F_apply,
    Blocks16.F_apply,contraction,contraction]

theorem physical (X : Slices16.Field) (J : Probe) :
    proj J (fun i j => both X 2 3 (first i) (last j)) =
      CFFock16.z B J (Blocks16.F X) (Blocks16.C X) := by
  have eq : (∑ i, ∑ j, J (B i) j * both X 2 3 (first i) (last j)) =
      -2 * CF16.volume pair (CF16.jf Fock16.C J (Blocks16.F X)) (Blocks16.C X) B := by
    rw [Fin.sum_univ_four,CF16.volume]
    simp (disch := decide) only [form,entry0,entry1,entry2,entry3,
      mul_left_comm _ (2:ℂ),mul_add,mul_sub,mul_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,← Finset.mul_sum]
    ring
  unfold proj CFFock16.z
  rw [eq]
  simp

end ZRows16
