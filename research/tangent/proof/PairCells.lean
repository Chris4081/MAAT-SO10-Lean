import OrbitExplicit

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open PairLift (blade)
abbrev Order10 := Equiv.Perm Orb
theorem blade4 : ∀ i, (blade i).card = 4 := by decide +kernel

def cell (f : Order10) (k : Fin 10) : Purity16.Blade :=
  ⟨(blade k).image f, (card_image_of_injective _ f.injective).trans (blade4 k)⟩

def cells {n : ℕ} (f : Fin n → Order10) (a : Fin n × Fin 10) := cell (f a.1) a.2
def Covers {n : ℕ} (f : Fin n → Order10) := Function.Surjective (cells f)

def hit (s : Tile) : ℕ := if 0 ∈ s ∧ 1 ∈ s then 1 else 0
theorem rowCount : ∀ a b : Orb, a ≠ b →
    let m := ∑ j : Fin 10, if a ∈ blade j ∧ b ∈ blade j then (1:ℕ) else 0
    m = 1 ∨ m = 4 := by decide +kernel

theorem hit_count (f : Order10) :
    ∃ r : ℕ, (∑ j, hit (cell f j).val) = 1+3*r := by
  have t := rowCount (f.symm 0) (f.symm 1) (f.symm.injective.ne (by decide))
  have a (j : Fin 10) : hit (cell f j).val =
      if f.symm 0 ∈ blade j ∧ f.symm 1 ∈ blade j then 1 else 0 := by
    have e (i : Orb) : i ∈ (blade j).image f ↔ f.symm i ∈ blade j := by
      rw [mem_image]
      constructor
      · rintro ⟨y,h,rfl⟩
        simpa using h
      exact fun h => ⟨_,h,f.apply_symm_apply _⟩
    simp only [hit,cell,e]
  simp_rw [a]
  rcases t with h|h
  · exact ⟨0,h⟩
  exact ⟨1,h⟩

theorem hit_total : (∑ b : Purity16.Blade, hit b.val) = 28 := by
  rw [← sum_subtype (univ.filter (fun t : Tile => t.card = 4))
    (p:=fun s => s.card=4) (by simp) hit]
  decide +kernel

theorem need22 {n : ℕ} (f : Fin n → Order10) (h : Covers f) : 22 ≤ n := by
  have a := Fintype.card_le_of_surjective (cells f) h
  rw [blade_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at a
  by_contra! less
  have b : n = 21 := by omega
  have bij : Function.Bijective (cells f) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h, by rw [blade_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,b]⟩
  have eq := Fintype.sum_bijective (cells f) bij (fun u => hit (cells f u).val)
    (fun s => hit s.val) (fun _ => rfl)
  rw [hit_total,Fintype.sum_prod_type] at eq
  choose r hr using fun i => hit_count (f i)
  change ∑ i, ∑ j, hit (cell (f i) j).val = 28 at eq
  simp_rw [hr] at eq
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
  omega

end PairProbe
#check PairProbe.blade4
#print axioms PairProbe.blade4
#check PairProbe.rowCount
#print axioms PairProbe.rowCount
#check PairProbe.hit_count
#print axioms PairProbe.hit_count
#check PairProbe.hit_total
#print axioms PairProbe.hit_total
#check PairProbe.need22
#print axioms PairProbe.need22
