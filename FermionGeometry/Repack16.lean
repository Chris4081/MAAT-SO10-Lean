import FermionGeometry.Blocks16

/-! Simultaneous reassembly of the C, F, B and E rows in the fixed 4+6 cut.
    The transformed field only serves to apply the Fock-space deletion estimate.
    Neither fixed particle number nor normalization is imposed on the new rows. -/
noncomputable section
namespace Repack16
open Slices16 DeletionFock16 Blocks16
set_option maxHeartbeats 5500000
set_option maxRecDepth 9000

abbrev Form := U →ₗ[ℂ] U →ₗ[ℂ] O

def two (T : Form) (s : Face4) : O :=
  if s = {0,1} then T (B 0) (B 1)
  else if s = {0,2} then T (B 0) (B 2)
  else if s = {0,3} then T (B 0) (B 3)
  else if s = {1,2} then T (B 1) (B 2)
  else if s = {1,3} then T (B 1) (B 3)
  else T (B 2) (B 3)

theorem two_apply (T : Form) (i j : Fin 4) (lt : i < j) : two T {i,j} = T (B i) (B j) := by
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [two] at lt ⊢

def rows (X : Slices16.Field) (T : Form) (b e : ℝ) (s : Face4) : O :=
  if s.card = 2 then two T s
  else if s.card = 3 then (b:ℂ) • row X s
  else if s.card = 0 then (e:ℂ) • row X s
  else row X s

def assemble (R : Face4 → O) : Slices16.Field :=
  WithLp.toLp 2 fun s => R (Slices16.equiv.symm s).1 (Slices16.equiv.symm s).2

theorem read_row (R : Face4 → O) (s : Face4) : row (assemble R) s = R s := by
  ext t : 1
  change R (Slices16.equiv.symm (Slices16.equiv (s,t))).1
    (Slices16.equiv.symm (Slices16.equiv (s,t))).2 = R s t
  rw [Equiv.symm_apply_apply]

theorem read_pair (X : Slices16.Field) (T : Form) (b e : ℝ) (i j : Fin 4) (lt : i < j) :
    row (assemble (rows X T b e)) {i,j} = T (B i) (B j) := by
  have n : ({i,j} : Face4).card = 2 := by simp [lt.ne]
  rw [read_row,rows,if_pos n,two_apply T i j lt]

theorem read_form (X : Slices16.Field) (T : Form) (b e : ℝ) (ht : CF16.skew T) :
    Blocks16.C (assemble (rows X T b e)) = T := by
  refine B.toBasis.ext fun i => B.toBasis.ext fun j => ?_
  change Blocks16.C (assemble (rows X T b e)) (B i) (B j) = T (B i) (B j)
  rw [C_apply]
  rcases lt_trichotomy i j with p|rfl|p
  · rw [if_pos p,read_pair X T b e i j p]
  · have z : (2:ℂ) • T (B i) (B i) = 0 := by
      rw [two_smul,add_eq_zero_iff_eq_neg];exact ht _ _
    simp only [lt_self_iff_false,if_false]
    exact ((smul_eq_zero.mp z).resolve_left (by norm_num)).symm
  · rw [if_neg (not_lt.mpr p.le),if_pos p,Finset.pair_comm,
        read_pair X T b e j i p]
    exact (ht _ _).symm

theorem repack (X : Slices16.Field) (T : Form) (b e : ℝ) (ht : CF16.skew T) :
    ∃ Z : Slices16.Field, Blocks16.C Z = T ∧ Blocks16.F Z = Blocks16.F X ∧
      row Z ∅ = (e:ℂ) • row X ∅ ∧ (∀ i : Fin 4, row Z {i}ᶜ = (b:ℂ) • row X {i}ᶜ) ∧
      mass first Z 1 = b^2 * mass first X 1 ∧ mass first Z 4 = e^2 * mass first X 4 ∧
      vn Z + 2 * yn Z ≤
        (mass first Z 1 + 2 * mass first Z 2 + 3 * mass first Z 3 + 4 * mass first Z 4)^2 / 4 := by
  let Z := assemble (rows X T b e)
  have he : row Z ∅ = (e:ℂ) • row X ∅ := by simp [Z,read_row,rows]
  have hb (i : Fin 4) : row Z {i}ᶜ = (b:ℂ) • row X {i}ᶜ := by
    simp [Z,read_row,rows,Finset.card_compl]
  refine ⟨Z,read_form X T b e ht,?_,he,hb,?_,?_,?_⟩
  · refine B.toBasis.ext fun i => ?_
    change Blocks16.F Z (B i) = Blocks16.F X (B i)
    rw [F_apply,F_apply]
    simp [Z,read_row,rows]
  · rw [mass_B,mass_B,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [mass_E,mass_E,he,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [← split_low,← weighted first Z]
    exact deletion Z (axis_orth first)

end Repack16
