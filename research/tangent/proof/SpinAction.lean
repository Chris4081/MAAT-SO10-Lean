import SpinBasis

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open Finset
theorem prod_hit (v : Four) (hv : Function.Injective v) (i : Orb) (a : ℂ) :
    (∏ k, if v k = i then a else 1) = if i ∈ supp v then a else 1 := by
  by_cases e : i ∈ supp v
  · rw [if_pos e]
    obtain ⟨l,_,hl⟩ := mem_image.mp e
    rw [prod_eq_single l,if_pos hl]
    · exact fun k _ kl => if_neg (fun h => kl (hv (h.trans hl.symm)))
    · simp
  rw [if_neg e]
  exact prod_eq_one fun k _ => if_neg fun h => e (mem_image.mpr ⟨k,mem_univ _,h⟩)

theorem spin_act (i j : Orb) (ne : i ≠ j) (a b : ℂ) (v : Four)
    (hv : Function.Injective v) (ψ : State) (alt : Alternating ψ)
    (occ : i ∈ supp v ∨ j ∈ supp v) :
    Unitary16.act (rot i j a b) ψ v =
    (if i ∈ supp v then a else 1)*(if j ∈ supp v then conj a else 1)*ψ v +
    (if i ∈ supp v then b else 1)*(if j ∈ supp v then -conj b else 1)*ψ (flip4 i j v) := by
  have diff : v ≠ flip4 i j v := by
    intro e
    rcases occ with hi|hj
    · obtain ⟨k,_,vk⟩ := mem_image.mp hi
      have := congrFun e k
      simp [flip4,vk,ne] at this
    obtain ⟨k,_,vk⟩ := mem_image.mp hj
    have := congrFun e k
    simp [flip4,vk,ne.symm] at this
  rw [Unitary16.act,← sum_subset (subset_univ ({v,flip4 i j v} : Finset Four)) (by
    intro w _ hw
    by_cases h : Function.Injective w
    · apply mul_eq_zero_of_left
      by_contra nz
      exact hw (by simpa only [mem_insert, mem_singleton] using stay_flip i j a b v w hv h nz)
    rw [repeated_zero alt h,mul_zero]),sum_insert (by simpa using diff),sum_singleton]
  have d (k : I) : rot i j a b (v k) (v k) =
      (if v k = i then a else 1)*(if v k = j then conj a else 1) := by
    unfold rot
    split_ifs <;> first | ring1 | grind
  have f (k : I) : rot i j a b (v k) (flip4 i j v k) =
      (if v k = i then b else 1)*(if v k = j then -conj b else 1) := by
    simp only [flip4,Function.comp_apply, Equiv.swap_apply_def,rot]
    split_ifs <;> first | ring1 | grind
  simp only [d,f,prod_mul_distrib,prod_hit v hv]

theorem spin_empty (i j : Orb) (a b : ℂ) (v : Four) (ψ : State)
    (hi : i ∉ supp v) (hj : j ∉ supp v) : Unitary16.act (rot i j a b) ψ v = ψ v := by
  have d (k : I) (l : Orb) : rot i j a b (v k) l = if l = v k then 1 else 0 := by
    rw [rot,if_neg (fun e => hi (mem_image.mpr ⟨k,mem_univ _,e⟩)),
      if_neg (fun e => hj (mem_image.mpr ⟨k,mem_univ _,e⟩))]
  rw [Unitary16.act,sum_eq_single v]
  · simp [d]
  · intro w _ nw
    obtain ⟨k,nk⟩ := not_forall.mp (mt funext nw)
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (by rw [d,if_neg nk])) _
  · simp

theorem flip_neg (i j : Orb) (ne : i ≠ j) (v : Four) (hv : Function.Injective v)
    (ψ : State) (alt : Alternating ψ) (hi : i ∈ supp v) (hj : j ∈ supp v) :
    ψ (flip4 i j v) = -ψ v := by
  obtain ⟨s,_,hs⟩ := mem_image.mp hi
  obtain ⟨t,_,ht⟩ := mem_image.mp hj
  have st : s ≠ t := fun e => ne (hs.symm.trans ((congrArg v e).trans ht))
  have eq : flip4 i j v = v ∘ Equiv.swap s t := by
    funext k
    have := @hv k s
    have := @hv k t
    simp only [flip4, Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> grind
  rw [eq,alt]
  simp [eps,Equiv.Perm.sign_swap st]

end BasisF
#check BasisF.prod_hit
#print axioms BasisF.prod_hit
#check BasisF.spin_act
#print axioms BasisF.spin_act
#check BasisF.spin_empty
#print axioms BasisF.spin_empty
#check BasisF.flip_neg
#print axioms BasisF.flip_neg
