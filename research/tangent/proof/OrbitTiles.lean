import OrbitConclusion

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

abbrev Ix := Fin 210
def tile (i : Ix) : Tile := (numbering i).val
def edge (i j : Ix) : ℝ := if (tile i ∩ tile j).card = 1 then 1 else 0
def nb (x u : Input) (i : Ix) := ∑ j, edge i j * ⟪x j, u j⟫_ℝ
def diag (x u v : Input) : Input := fun i => nb x u i • v i
def quad (x u v w : Input) := ∑ i, nb x u i * ⟪v i, w i⟫_ℝ

theorem swap_nb (x u : Input) : nb x u = nb u x := by
  funext i
  unfold nb
  exact sum_congr rfl fun j _ => by rw [real_inner_comm (u j) (x j)]

theorem swap_pairs (x u v w : Input) : quad x u v w = quad v w x u := by
  simp only [quad,nb,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : edge j i = edge i j := by unfold edge; rw [inter_comm]
  rw [h];ring

theorem swap_last (x u v w : Input) : quad x u v w = quad x u w v := by
  unfold quad
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (w i) (v i)]

theorem tile_sum (f : Tile → ℝ) (z : ∀ A, A.card ≠ 4 → f A = 0) :
    ∑ A, f A = ∑ i, f (tile i) := by
  have e : ∑ A : Tile with A.card = 4, f A = ∑ A, f A := by
    refine sum_subset (subset_univ _) ?_
    intro A _ h
    exact z A (by simpa using h)
  rw [←e,sum_subtype _ (p:=fun s => s.card=4) (by simp)]
  exact Fintype.sum_equiv numbering.symm (fun s => f s.val)
    (fun i => f (tile i)) (fun s => by simp [tile])

theorem at_tile (x : Input) (i : Ix) : load x (tile i) = x i := by
  simpa only [tile,Equiv.symm_apply_apply] using load_at x (numbering i)

theorem mass_quad (x : Input) : oneMass x = quad x x x x := by
  rw [oneMass,Fintype.sum_prod_type]
  rw [tile_sum (fun A => ∑ B, Single.term x (A,B)) (by
    intro A h
    simp [Single.term,load_grade x A h])]
  unfold quad
  refine sum_congr rfl fun i _ => ?_
  rw [tile_sum (fun B => Single.term x (tile i,B)) (by
    intro B h
    simp [Single.term,load_grade x B h])]
  rw [nb,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [Single.term,edge,at_tile,real_inner_self_eq_norm_sq]
  split <;> ring

theorem scalar_sum (x u : Input) : scalar x u = ∑ i, ⟪x i, u i⟫_ℝ := by
  unfold scalar
  rw [real_line,one_smul,N,N,N,←sum_sub_distrib,←sum_sub_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply,norm_add_sq_real]
  ring

theorem diag_eval (x u v w : Input) : scalar (diag x u v) w = quad x u v w := by
  rw [scalar_sum]
  unfold quad diag
  exact sum_congr rfl fun i _ => real_inner_smul_left _ _ _

end FrameBudget
#check FrameBudget.swap_nb
#print axioms FrameBudget.swap_nb
#check FrameBudget.swap_pairs
#print axioms FrameBudget.swap_pairs
#check FrameBudget.swap_last
#print axioms FrameBudget.swap_last
#check FrameBudget.tile_sum
#print axioms FrameBudget.tile_sum
#check FrameBudget.at_tile
#print axioms FrameBudget.at_tile
#check FrameBudget.mass_quad
#print axioms FrameBudget.mass_quad
#check FrameBudget.scalar_sum
#print axioms FrameBudget.scalar_sum
#check FrameBudget.diag_eval
#print axioms FrameBudget.diag_eval
