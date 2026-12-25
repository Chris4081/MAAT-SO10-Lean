import Ten.Blade

/- Compress to a specified set of allowed orbitals. This counts ordered
   pairs by two creation traces, rather than identifying their signs. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open DeletionFock16 (pair phase phase_norm pair_formula pair_put)
set_option maxHeartbeats 6500000

def mask (S : Finset Orb) (X : Space) : Space :=
  WithLp.toLp 2 fun A => if A ⊆ S then X A else 0

def disjointMass (x : Input) (j : Fin 210) :=
  ∑ A : Finset Orb, if Disjoint A (numbering j).val then ‖load x A‖^2 else 0

theorem mask_disjoint (x : Input) (j : Fin 210) :
    ‖mask (numbering j).valᶜ (load x)‖^2 = disjointMass x j := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun A _ => ?_
  have eq : A ⊆ (numbering j).valᶜ ↔ Disjoint A (numbering j).val := by
    simp [Finset.subset_iff,Finset.disjoint_left]
  by_cases h : Disjoint A (numbering j).val <;> simp [mask,eq,h]

theorem mask_put (S : Finset Orb) (X : Space) (i : Orb) :
    mask S (put i X) = if i ∈ S then put i (mask S X) else 0 := by
  ext A : 1
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have eq : A.erase i ⊆ S ↔ A ⊆ S := by
      constructor
      · intro h a ha
        by_cases e : a=i
        · exact e.symm ▸ hi
        exact h (Finset.mem_erase.mpr ⟨e,ha⟩)
      · intro h
        exact (Finset.erase_subset _ _).trans h
    by_cases h : A ⊆ S <;> simp [mask,put_at,eq,h]
  · rw [if_neg hi]
    by_cases h : A ⊆ S
    · have a : i ∉ A := fun e => hi (h e)
      simp [mask,put_at,a]
    · simp [mask,h]

theorem mask_trace (S : Finset Orb) (X : Space) {m : ℕ} (hx : grade m X) :
    (∑ i, ‖mask S (put i X)‖^2) = ((S.card:ℝ) - m)*‖mask S X‖^2 := by
  have g : grade m (mask S X) := by
    intro A a
    simp [mask,hx A a]
  have z : (∑ i ∈ S, CPair.occ (mask S X) i) = (m:ℝ)*‖mask S X‖^2 := by
    rw [← trace_take _ g]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    change CPair.occ (mask S X) i = 0
    rw [CPair.occ_sum]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases h : i ∈ A
    · have b : ¬ A ⊆ S := fun p => hi (p h)
      simp [mask,b]
    simp [h]
  have red (i : Orb) : ‖mask S (put i X)‖^2 =
      if i ∈ S then ‖mask S X‖^2 - CPair.occ (mask S X) i else 0 := by
    by_cases hi : i ∈ S <;> simp [mask_put,hi,CPair.putnorm]
  simp only [red,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,z]
  ring

theorem mask_top (S : Finset Orb) (X : Space) (hx : grade S.card X) :
    ‖mask S X‖^2 = ‖X S‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single_of_mem S (Finset.mem_univ _)]
  · simp [mask]
  intro A _ ne
  by_cases h : A ⊆ S
  · have a : A.card ≠ S.card := fun e => ne (Finset.eq_of_subset_of_card_le h e.ge)
    simp [mask,hx A a]
  simp [mask,h]

theorem blade_top (x : Input) (j : Fin 210) (a b : Orb) :
    bladeMixed x j a b = phase (numbering j).val *
      put b (put a (load x)) (numbering j).valᶜ := by
  rw [bladeMixed,pair_put,pair_formula,
    Finset.sum_eq_single_of_mem (numbering j).val (Finset.mem_univ _)]
  · rw [bladeLoad,if_pos rfl,mul_one]
  intro A _ ne
  rw [bladeLoad,if_neg ne,mul_zero,zero_mul]

theorem blade_mixed_mass (x : Input) (j : Fin 210) :
    (∑ a, ∑ b, ‖bladeMixed x j a b‖^2) = 2*disjointMass x j := by
  let S := (numbering j).valᶜ
  have card : S.card = 6 := by
    rw [Finset.card_compl,(numbering j).property]
    decide
  have up {m : ℕ} {X : Space} (hx : grade m X) (i : Orb) : grade (m+1) (put i X) := by
    intro A h
    rw [put_at]
    split
    · rename_i hi
      have ha := Finset.card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
      rw [hx _ (by rw [Finset.card_erase_of_mem hi];omega),mul_zero]
    · rfl
  have term (a b : Orb) :
      ‖bladeMixed x j a b‖^2 = ‖mask S (put b (put a (load x)))‖^2 := by
    rw [blade_top,norm_mul,phase_norm,one_mul,mask_top S _ (by
      rw [card];exact up (up (load_grade x) a) b)]
  simp_rw [term,show ∀ a, (∑ b, ‖mask S (put b (put a (load x)))‖^2) =
      ((S.card:ℝ) - 5)*‖mask S (put a (load x))‖^2 from
    fun a => by simpa using mask_trace S _ (up (load_grade x) a)]
  rw [← Finset.mul_sum,mask_trace _ _ (load_grade x),card,← mask_disjoint]
  unfold S
  norm_num

end Ten
#check Ten.mask_disjoint
#print axioms Ten.mask_disjoint
#check Ten.mask_put
#print axioms Ten.mask_put
#check Ten.mask_trace
#print axioms Ten.mask_trace
#check Ten.mask_top
#print axioms Ten.mask_top
#check Ten.blade_top
#print axioms Ten.blade_top
#check Ten.blade_mixed_mass
#print axioms Ten.blade_mixed_mass
