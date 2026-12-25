import SpinAction

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open Finset
def turn (x : Input) (i j : Orb) (a b : ℂ) := Cut16.move (rot i j a b) x
def observed (x : Input) (v : Four) := (Real.sqrt 24 : ℂ) * tensor (load x) v
theorem observed_norm (x : Input) (v : Four) (hv : Function.Injective v) :
    ‖observed x v‖ = ‖load x (supp v)‖ := by
  have t : (Real.sqrt 24 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  rw [observed,tensor,mul_div_cancel₀ _ t,norm_mul,orient_unit v hv,one_mul]

theorem spin_opp (x : Input) (i j : Orb) (ne : i ≠ j) (a b : ℂ) (v : Four) :
    ‖observed (turn x i j (-conj b) (conj a)) v‖ =
    ‖observed (turn x i j a b) (flip4 i j v)‖ := by
  let d (r : Orb) : ℂ := if r = j then -1 else 1
  have row (r s : Orb) : rot i j (-conj b) (conj a) r s =
      d r * rot i j a b (Equiv.swap i j r) s := by
    by_cases h : r = i
    · subst r; simp [rot,d,ne,ne.symm]
    by_cases l : r = j
    · subst r
      simp [rot,d,ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne h l,rot,d,h,l]
  have dn : ‖∏ k, d (v k)‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun k _ => by unfold d;split <;> simp
  unfold observed turn
  rw [Cut16.transform,Cut16.transform,Unitary16.act,Unitary16.act]
  simp only [row,prod_mul_distrib,mul_assoc,← Finset.mul_sum,flip4,Function.comp_apply]
  rw [norm_mul,norm_mul _ (∑ _, _),dn,one_mul,← norm_mul]

def rename (i j : Orb) : Equiv.Perm (Finset Orb) :=
  Equiv.finsetCongr (Equiv.swap i j)

theorem opp_weights (x : Input) (i j : Orb) (ne : i ≠ j) (a b : ℂ) (s : Finset Orb) :
    ‖load (turn x i j (-conj b) (conj a)) s‖ =
    ‖load (turn x i j a b) (rename i j s)‖ := by
  have image : rename i j s = s.image (Equiv.swap i j) := by
    exact map_eq_image _ _
  by_cases k : s.card = 4
  · let v := labels ⟨s,k⟩
    have e : supp v = s := supp_labels ⟨s,k⟩
    have f : supp (flip4 i j v) = rename i j s := by
      rw [image,← e]; simp [Purity16.supp,flip4,image_image]
    have hv : Function.Injective v := (supp_card v).mp (by rw [e];exact k)
    have hf : Function.Injective (flip4 i j v) := (Equiv.swap i j).injective.comp hv
    have t := spin_opp x i j ne a b v
    rw [observed_norm _ _ hv, observed_norm _ _ hf,e,f] at t
    exact t
  have l : (rename i j s).card ≠ 4 := by rw [image, card_image_of_injective _ (Equiv.swap i j).injective];exact k
  rw [load_grade _ _ k,load_grade _ _ l]

theorem mass_opp (x : Input) (i j : Orb) (ne : i ≠ j) (a b : ℂ) :
    oneMass (turn x i j (-conj b) (conj a)) = oneMass (turn x i j a b) := by
  unfold oneMass
  refine Fintype.sum_equiv (Equiv.prodCongr (rename i j) (rename i j)) _ _ ?_
  rintro ⟨s,t⟩
  have k : (rename i j s ∩ rename i j t).card = (s ∩ t).card := by
    change (s.map (Equiv.swap i j).toEmbedding ∩ t.map (Equiv.swap i j).toEmbedding).card = _
    rw [← map_inter,card_map]
  simp only [Single.term,Equiv.prodCongr_apply,Prod.map_apply,k,opp_weights x i j ne]

end BasisF
#check BasisF.observed_norm
#print axioms BasisF.observed_norm
#check BasisF.spin_opp
#print axioms BasisF.spin_opp
#check BasisF.opp_weights
#print axioms BasisF.opp_weights
#check BasisF.mass_opp
#print axioms BasisF.mass_opp
