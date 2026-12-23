import ProjectionCompatibility.Blocks
namespace FullPf
open Matrix Equiv Finset
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

theorem isolated (A B : Matrix (Rows r) (Rows r) K) (x y : Rows r)
    (h : ∀ i j, i ≠ x → j ≠ x → A i j = B i j)
    (h1 : A x y = B x y) (h2 : A y x = B y x)
    (hl : ∀ j, j ≠ x → A y j = 0) (hr : ∀ j, j ≠ x → A j y = 0)
    (hne : y ≠ x) : pf A = pf B := by
  unfold pf
  congr 1
  apply sum_congr rfl
  intro σ _
  congr 1
  obtain ⟨⟨k,b⟩,hk⟩ := σ.surjective y
  have hh (t : Bool) (ht : σ (k,t) = x)
      (he : A (σ (k,false)) (σ (k,true)) = B (σ (k,false)) (σ (k,true))) :
      (∏ i : Fin r, A (σ (i,false)) (σ (i,true))) =
       ∏ i : Fin r, B (σ (i,false)) (σ (i,true)) := by
    apply prod_congr rfl
    intro i _
    by_cases hi : i=k
    · exact hi.symm ▸ he
    · have hnx (c : Bool) : σ (i,c) ≠ x := by rw [← ht]; exact σ.injective.ne (by simp [hi])
      exact h _ _ (hnx _) (hnx _)
  cases b
  · by_cases hx : σ (k,true) = x
    · exact hh _ hx (by rw [hk,hx,h2])
    · have hz := hl _ hx
      have hz' := (h y _ hne hx).symm.trans hz
      rw [prod_eq_zero (mem_univ k) (by rw [hk,hz]),prod_eq_zero (mem_univ k) (by rw [hk,hz'])]
  · by_cases hx : σ (k,false) = x
    · exact hh _ hx (by rw [hk,hx,h1])
    · have hz := hr _ hx
      have hz' := (h _ y hx hne).symm.trans hz
      rw [prod_eq_zero (mem_univ k) (by rw [hk,hz]),prod_eq_zero (mem_univ k) (by rw [hk,hz'])]

def J (a : Fin r → K) := skew a (1 : Matrix (Rows r) (Rows r) K)

theorem J_pf [CharZero K] (a : Fin r → K) : pf (J a) = ∏ j, a j := by
  rw [J,pf_square,det_one,mul_one]

theorem J_entry (d : Fin r → K) (i j : Fin r) (b c : Bool) :
    J d (i,b) (j,c) =
      if i=j ∧ b≠c then (if b then -d i else d i) else 0 := by
  cases b <;> cases c <;>
    simp [J,skew,edge,Matrix.one_apply,mul_ite]
  all_goals split_ifs with h1 <;> simp_all [eq_comm]

def mate (x : Rows r) : Rows r := (x.1,!x.2)
@[simp] lemma mate_ne (x : Rows r) : mate x ≠ x := by
  rcases x with ⟨i,_|_⟩ <;> simp [mate]
@[simp] lemma mate_invol (x : Rows r) : mate (mate x) = x := by simp [mate]

lemma J_off (a : Fin r → K) (i j : Rows r) (hj : j ≠ mate i) :
    J a i j = 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [mate,J_entry,eq_comm] at hj ⊢ <;> simp_all

lemma J_flip (a : Fin r → K) (i j : Rows r) : J a i j = -J a j i := by
  have he : (J a)ᵀ = -J a := by simp [J,skew,transpose_sub]
  exact congrArg (fun B : Matrix _ _ K => B j i) he

theorem pf_isolated [CharZero K] (a : Fin r → K) (A : Matrix (Rows r) (Rows r) K)
    (hA : Aᵀ = -A) (x : Rows r)
    (h : ∀ i j, i ≠ x → j ≠ x → A i j = J a i j) :
    pf A = (if x.2 then -A x (mate x) else A x (mate x)) *
      ∏ j ∈ univ.erase x.1, a j := by
  let t := if x.2 then -A x (mate x) else A x (mate x)
  let c := Function.update a x.1 t
  have he : A x (mate x) = J c x (mate x) := by
    rcases x with ⟨i,_|_⟩ <;> simp [J_entry,mate,c,t]
  have rev (i j) : A i j = -A j i := congrArg (fun B : Matrix _ _ K => B j i) hA
  have hl (j) (hj : j ≠ x) : A (mate x) j = 0 := by
    rw [h _ _ (mate_ne x) hj]
    exact J_off _ _ _ (by simpa using hj)
  have heq : pf A = pf (J c) := by
    apply isolated _ _ x (mate x) _ he _ hl _ (mate_ne _)
    · intro i j hi hj
      rw [h i j hi hj]
      by_cases hj' : j = mate i
      · subst j
        have hn : i.1 ≠ x.1 := by
          intro hix
          apply hj
          rcases i with ⟨i,b⟩
          rcases x with ⟨k,b'⟩
          change i = k at hix
          subst k
          cases b <;> cases b' <;> simp [mate] at hi ⊢
        rcases i with ⟨i,b⟩
        simp only [mate,J_entry]
        rw [show c i = a i from Function.update_of_ne hn _ _]
      · rw [J_off _ _ _ hj',J_off _ _ _ hj']
    · rw [rev, J_flip c, he]
    · intro j hj; rw [rev,hl j hj,neg_zero]
  rw [heq,J_pf,← mul_prod_erase _ _ (mem_univ x.1)]
  have hec : c x.1 = t := Function.update_self _ _ _
  rw [hec]
  exact congrArg (t * ·) (prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)

end
end FullPf
