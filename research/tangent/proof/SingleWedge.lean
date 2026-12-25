import SingleSum
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open DeletionFock16

def hole (i j : Orb) := ({i,j} : Blade)ᶜ
def other (S : Blade) (i j : Orb) := (Sᶜ.erase i).erase j

theorem single_coeff (x : Input) (i j : Orb) :
    missing x i j ≤ mass x (hole i j)^2 := by
  rw [missing_sym,missing,CPair.coeff,pair_put,pair_formula]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  let f (S : Blade) := ‖phase S * load x S * put i (put j (load x)) Sᶜ‖
  let E := Finset.univ.filter fun S => f S ≠ 0
  let assign (S : Blade) := (S,other S i j)
  have a : ∑ S, f S = ∑ S ∈ E, f S := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro S _ h
    exact not_ne_iff.mp (fun t => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩))
  have ok (S : Blade) (hs : S ∈ E) :
      assign S ∈ (edges (supp x)).filter (fun e => out e = hole i j) ∧
      f S = val x (assign S) := by
    have ne := (Finset.mem_filter.mp hs).2
    have l : i ∈ Sᶜ := by
      by_contra v
      exact ne (by unfold f; rw [put_at,if_neg v,mul_zero,norm_zero])
    have r : j ∈ Sᶜ.erase i := by
      by_contra v
      exact ne (by unfold f; rw [put_at,if_pos l,put_at,if_neg v,mul_zero,mul_zero,norm_zero])
    have t : f S = size x S * size x (other S i j) := by
      simp only [f,put_at,if_pos l,if_pos r,norm_mul,phase_norm,ToPair.sg_length,one_mul]
      rfl
    have e : Ed (supp x) S (other S i j) := by
      refine ⟨(on x S).mpr ?_,(on x _).mpr ?_,?_⟩
      · intro z
        exact ne (by rw [t]; simp [size,z])
      · intro z
        exact ne (by rw [t]; simp [size,z])
      refine Finset.disjoint_left.mpr fun k hi ht => ?_
      exact (Finset.mem_compl.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2) hi
    have w : S ∪ other S i j = hole i j := by
      have ni := Finset.mem_compl.mp l
      have nj := Finset.mem_compl.mp (Finset.mem_erase.mp r).2
      ext k
      simp only [other,hole,Finset.mem_union,Finset.mem_erase,Finset.mem_compl,
        Finset.mem_insert,Finset.mem_singleton]
      by_cases ki : k = i
      · subst k; simp [ni]
      by_cases kj : k = j
      · subst k; simp [nj]
      simp [ki,kj]; exact em _
    exact ⟨Finset.mem_filter.mpr ⟨(mem _ _).mpr e,w⟩,t⟩
  have sub : E.image assign ⊆ (edges (supp x)).filter (fun e => out e = hole i j) := by
    intro v hv
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hv
    exact (ok S hS).1
  have inj : Set.InjOn assign (E : Set Blade) := fun _ _ _ _ h => congrArg Prod.fst h
  change (∑ S, f S) ≤ _
  rw [a,mass]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f:=val x) (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [Finset.sum_image inj]
  exact le_of_eq (Finset.sum_congr rfl fun S h => (ok S h).2)

theorem hole_inj {i j k l : Orb} (ij : i < j) (kl : k < l)
    (e : hole i j = hole k l) : (i,j) = (k,l) := by
  have a : ({i,j} : Blade) = {k,l} := by simpa [hole] using congrArg (fun A : Blade => Aᶜ) e
  have p : i = k ∨ i = l := by simpa using (show i ∈ ({k,l} : Blade) from a ▸ (by simp))
  have q : j = k ∨ j = l := by simpa using (show j ∈ ({k,l} : Blade) from a ▸ (by simp))
  rcases p with h|h <;> rcases q with u|u
  · exact False.elim (ij.ne (h.trans u.symm))
  · exact Prod.ext h u
  · exact False.elim (kl.not_ge (by rw [←u,←h]; exact ij.le))
  · exact False.elim (ij.ne (h.trans u.symm))

theorem wedge (x : Input) : W x ≤ squareSum x := by
  let E := (Finset.univ ×ˢ Finset.univ).filter fun p : Orb × Orb => p.1 < p.2
  let label := fun p : Orb × Orb => hole p.1 p.2
  have u : ∑ p ∈ E, missing x p.1 p.2 = W x := by
    have sp (i j : Orb) : missing x i j = (if i < j then missing x i j else 0) +
        (if j < i then missing x j i else 0) := by
      rcases lt_trichotomy i j with u|u|u
      · simp [u,not_lt.mpr u.le]
      · subst j; simp [missing_diag]
      · simp [u,not_lt.mpr u.le,missing_sym x i j]
    have split : (∑ i, ∑ j, missing x i j) = 2*∑ p ∈ E, missing x p.1 p.2 := by
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [sp]
      unfold E
      rw [Finset.sum_filter,Finset.sum_product]
      simp only [Finset.sum_add_distrib,two_mul]
      rw [Finset.sum_comm (f:=fun i j => if j < i then missing x j i else 0)]
    linarith only [split,missing_total x]
  have inj : Set.InjOn label (E : Set (Orb × Orb)) :=
    fun _ h _ g e => hole_inj (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2 e
  have z := Finset.sum_le_univ_sum_of_nonneg (s:=E.image label)
    (fun S => sq_nonneg (mass x S))
  rw [Finset.sum_image inj] at z
  rw [←u]
  exact le_trans (Finset.sum_le_sum fun p _ => single_coeff x p.1 p.2) z

end Single
#check Single.single_coeff
#print axioms Single.single_coeff
#check Single.hole_inj
#print axioms Single.hole_inj
#check Single.wedge
#print axioms Single.wedge
