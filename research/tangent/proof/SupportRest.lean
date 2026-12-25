import Conclusion
import Rank

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open DeletionFock16 (pair pair_put pair_neg10)

def hits (j l : Fin 210) := ((numbering j).val ∩ (numbering l).val).card

def entry (x : Input) (j l h : Fin 210) : PairSpace :=
  (x l*x h) • cut j (bladeForm (bladeUnit h) l)

theorem load_expand (x : Input) :
    load x = ∑ l, x l • load (bladeUnit l) := by
  ext A : 1
  simp only [eval_sum,PiLp.smul_apply,smul_eq_mul,bladeLoad]
  by_cases ha : A.card = 4
  · let i := numbering.symm ⟨A,ha⟩
    have e : (numbering i).val = A := by simp [i]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [e,if_pos rfl,mul_one,load_at x ⟨A,ha⟩]
    intro l _ hl
    have ne : A ≠ (numbering l).val := fun he =>
      hl (numbering.injective (Subtype.ext (he.symm.trans e.symm)))
    rw [if_neg ne,mul_zero]
  · rw [load_grade _ A ha]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have ne : A ≠ (numbering l).val := fun he => ha (he.symm ▸ (numbering l).property)
    rw [if_neg ne,mul_zero]

theorem entry_swap (x : Input) (j l h : Fin 210) :
    entry x j l h = entry x j h l := by
  have e : bladeForm (bladeUnit h) l = bladeForm (bladeUnit l) h := by
    ext ⟨a,b⟩ : 1
    simp only [bladeForm,PiLp.toLp_apply,bladeMixed]
    rw [pair_neg10,← pair_put b,pc b a,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
  rw [entry,entry,e,mul_comm]

theorem entry_support (x : Input) (j l h : Fin 210)
    (bad : hits j l + hits j h ≠ 4) : entry x j l h = 0 := by
  suffices hh : cut j (bladeForm (bladeUnit h) l) = 0 by rw [entry,hh,smul_zero]
  ext ⟨a,b⟩ : 1
  by_cases ok : (a,b) ∈ allowedPairs j
  · simp only [Seven.cut,PiLp.toLp_apply,if_pos ok,bladeForm,PiLp.zero_apply,blade_top]
    simp only [allowedPairs,Finset.mem_filter,Finset.mem_univ,true_and] at ok
    have ne : (((numbering l).valᶜ.erase b).erase a) ≠ (numbering h).val := by
      intro he
      apply bad
      have u : (numbering j).val ∩ (numbering h).val =
          (numbering j).val \ (numbering l).val := by
        rw [←he]
        ext i
        by_cases hi : i ∈ (numbering j).val
        · have ia : i ≠ a := fun e => ok.1 (e ▸ hi)
          have ib : i ≠ b := fun e => ok.2 (e ▸ hi)
          simp [hi,ia,ib]
        simp [hi]
      rw [hits,hits,u,add_comm,Finset.card_sdiff_add_card_inter,(numbering j).property]
    rw [put_at]
    split
    · rw [put_at]
      split <;> simp [bladeLoad,ne]
    · simp
  simp [Seven.cut,ok]

theorem eval_pair (y : Fin 210 → PairSpace) (s : Orb × Orb) :
    (∑ i, y i) s = ∑ i, y i s := by
  exact map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Orb × Orb => ℂ) s) y Finset.univ

theorem sum_entry (x : Input) (j l : Fin 210) :
    ∑ h, entry x j l h = x l • cut j (bladeForm x l) := by
  ext ⟨a,b⟩ : 1
  by_cases ok : (a,b) ∈ allowedPairs j
  · simp only [entry,eval_pair,PiLp.smul_apply,smul_eq_mul,Seven.cut,PiLp.toLp_apply,
      if_pos ok,bladeForm,bladeMixed]
    conv => rhs; rw [load_expand x]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp [entry,eval_pair,Seven.cut,ok]

theorem sum_blades (x : Input) (j : Fin 210) :
    ∑ l, ∑ h, entry x j l h = maskedForm x (allowedPairs j) := by
  simp_rw [sum_entry]
  ext ⟨a,b⟩ : 1
  by_cases ok : (a,b) ∈ allowedPairs j
  · simp only [eval_pair,PiLp.smul_apply,smul_eq_mul,Seven.cut,PiLp.toLp_apply,
      if_pos ok,bladeForm,bladeMixed,maskedForm,CPair.coeff]
    conv => rhs; enter [1,2]; rw [load_expand x]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp [eval_pair,Seven.cut,ok,maskedForm]

end Rest
#check Rest.load_expand
#print axioms Rest.load_expand
#check Rest.entry_swap
#print axioms Rest.entry_swap
#check Rest.entry_support
#print axioms Rest.entry_support
#check Rest.sum_entry
#print axioms Rest.sum_entry
#check Rest.sum_blades
#print axioms Rest.sum_blades

#check Rest.eval_pair
#print axioms Rest.eval_pair
