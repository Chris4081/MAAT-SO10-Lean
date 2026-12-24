import FermionGeometry.Slices16
import FermionGeometry.CFCore16
noncomputable section
namespace Blocks16
open Fock16 Slices16 DeletionFock16
set_option maxHeartbeats 7800000
set_option maxRecDepth 9000
abbrev U := V (Fin 4)
abbrev O := H (Fin 6)
abbrev B := EuclideanSpace.basisFun (Fin 4) ℂ

def C (X : Slices16.Field) : U →ₗ[ℂ] U →ₗ[ℂ] O :=
  B.toBasis.constr ℂ fun i => B.toBasis.constr ℂ fun j =>
    if i < j then row X {i,j} else if j < i then -row X {i,j} else 0
def F (X : Slices16.Field) : U →ₗ[ℂ] O := B.toBasis.constr ℂ fun i => row X {i}

theorem C_apply (X : Slices16.Field) (i j : Fin 4) :
    C X (B i) (B j) = if i < j then row X {i,j} else if j < i then -row X {i,j} else 0 := by
  change C X (B.toBasis i) (B.toBasis j) = _
  rw [C,Module.Basis.constr_basis,Module.Basis.constr_basis]

theorem F_apply (X : Slices16.Field) (i : Fin 4) : F X (B i) = row X {i} := by
  change F X (B.toBasis i) = _
  rw [F, Module.Basis.constr_basis]

theorem C_skew (X : Slices16.Field) : CF16.skew (C X) := by
  have eq : C X = -(C X).flip := by
    refine B.toBasis.ext fun i => B.toBasis.ext fun j => ?_
    change C X (B i) (B j) = -C X (B j) (B i)
    rw [C_apply,C_apply,Finset.pair_comm j i]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst i;simp
    · simp [h,not_lt.mpr h.le]
  intro x y
  exact congrArg (fun A : U →ₗ[ℂ] U →ₗ[ℂ] O => A x y) eq

theorem C_scaled (X : Slices16.Field) :
    C (scaled first X) = (0.897:ℂ) • C X := by
  refine B.toBasis.ext fun i => B.toBasis.ext fun j => ?_
  change C (scaled first X) (B i) (B j) = (0.897:ℂ) • C X (B i) (B j)
  rw [C_apply,C_apply,row_scaled]
  by_cases e : i = j
  · subst i;simp
  have h : ({i,j} : Face4).card = 2 := by simp [e]
  rw [h,show (↑(wt (4-2)):ℂ) = 0.897 by norm_num [wt]]
  split
  · rfl
  · split <;> simp only [smul_neg,smul_zero]

theorem F_scaled (X : Slices16.Field) : F (scaled first X) = F X := by
  refine B.toBasis.ext fun i => ?_
  change F (scaled first X) (B i) = F X (B i)
  rw [F_apply,F_apply,row_scaled]
  norm_num [wt]

theorem E_scaled (X : Slices16.Field) :
    row (scaled first X) ∅ = (0.65:ℂ) • row X ∅ := by
  rw [row_scaled]
  norm_num [wt]

theorem mass_C (X : Slices16.Field) :
    mass first X 2 = CF16.sq B (C X) := by
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=2) =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  rw [mass_row,← Finset.sum_filter,filter,CF16.split B (C_skew X)]
  unfold CF16.pp CF16.mm
  simp only [Finset.sum_insert (by decide : ({0,1}:Face4) ∉ ({{0,2},{0,3},{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({0,2}:Face4) ∉ ({{0,3},{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({0,3}:Face4) ∉ ({{1,2},{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({1,2}:Face4) ∉ ({{1,3},{2,3}}:Finset Face4)),
    Finset.sum_insert (by decide : ({1,3}:Face4) ∉ ({{2,3}}:Finset Face4)),
    Finset.sum_singleton,C_apply]
  simp only [if_pos (by decide : (0:Fin 4)<1),if_pos (by decide : (0:Fin 4)<2),
    if_pos (by decide : (0:Fin 4)<3),if_pos (by decide : (1:Fin 4)<2),
    if_pos (by decide : (1:Fin 4)<3),if_pos (by decide : (2:Fin 4)<3)]
  ring

theorem mass_F (X : Slices16.Field) :
    mass first X 3 = CF16.mass B (F X) := by
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=3) =
      {{0},{1},{2},{3}} := by decide
  rw [mass_row,← Finset.sum_filter,filter]
  simp only [CF16.mass,F_apply]
  simp [Fin.sum_univ_four,add_assoc]

theorem mass_E (X : Slices16.Field) : mass first X 4 = ‖row X ∅‖^2 := by
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=4) = {∅} := by decide
  rw [mass_row,← Finset.sum_filter,filter,Finset.sum_singleton]

theorem mass_A (X : Slices16.Field) : mass first X 0 = ‖row X Finset.univ‖^2 := by
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=0) = {Finset.univ} := by decide
  rw [mass_row,← Finset.sum_filter,filter,Finset.sum_singleton]

theorem mass_B (X : Slices16.Field) :
    mass first X 1 = ∑ i : Fin 4, ‖row X {i}ᶜ‖^2 := by
  have filter : (Finset.univ.filter fun s : Face4 => 4-s.card=1) =
      {{0}ᶜ,{1}ᶜ,{2}ᶜ,{3}ᶜ} := by decide
  rw [mass_row,← Finset.sum_filter,filter]
  simp [Fin.sum_univ_four,add_assoc]

end Blocks16
