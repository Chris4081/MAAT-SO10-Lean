import TwinBase

noncomputable section
namespace RestPair
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Rest
set_option maxHeartbeats 3200000

def Within (x : Input) (U : Finset Orb) : Prop :=
  ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ Twins x i j

def NoThree (x : Input) (U : Finset Orb) : Prop :=
  ∀ A : Finset Orb, load x A ≠ 0 → (A ∩ U).card ≠ 3

theorem retain (x : Input) (U : Finset Orb) (nt : NoThree x U)
    (a b : Orb) (ha : a ∈ U) (hb : b ∈ U) (ab : b ≠ a) (tw : Twins x a b) :
    NoThree x (U \ {a,b}) := by
  intro A h
  have ca : A.card = 4 := by by_contra ne;exact h (load_grade x A ne)
  rw [← Finset.inter_sdiff_assoc]
  by_cases aa : a ∈ A
  · have bb := (tw A h).mp aa
    have incl : ({a,b} : Finset Orb) ⊆ A ∩ U := by simp [Finset.insert_subset_iff,aa,bb,ha,hb]
    rw [Finset.card_sdiff_of_subset incl,show ({a,b} : Finset Orb).card = 2 from by simp [Ne.symm ab]]
    have le : (A ∩ U).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    omega
  · have bb := mt (tw A h).mpr aa
    have dj : Disjoint (A ∩ U) ({a,b} : Finset Orb) := by
      rw [Finset.disjoint_left]
      intro i hi
      have ih := (Finset.mem_inter.mp hi).1
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction
    rw [Finset.sdiff_eq_self_of_disjoint dj]
    exact nt A h

/-- If removing a twin pair separates a third equivalent orbital from its
    peers, the fourth element of a supporting blade must be a remaining twin. -/
theorem remove (x : Input) (cover : Covered x) (U : Finset Orb)
    (wt : Within x U) (nt : NoThree x U)
    (a b : Orb) (ha : a ∈ U) (hb : b ∈ U) (ab : b ≠ a) (tw : Twins x a b) :
    Within x (U \ {a,b}) := by
  intro i hi
  obtain ⟨iu,io⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨j,ju,ji,tj⟩ := wt i iu
  by_cases jo : j ∈ ({a,b} : Finset Orb)
  · have eq (A : Finset Orb) (h : load x A ≠ 0) : (i ∈ A ↔ a ∈ A) := by
      have m := tj A h
      simp only [Finset.mem_insert,Finset.mem_singleton] at jo
      rcases jo with rfl | rfl
      · exact m
      · exact m.trans (tw A h).symm
    obtain ⟨A,h,ia⟩ := cover i
    have aa := (eq A h).mp ia
    have bb := (tw A h).mp aa
    have ca : A.card = 4 := by by_contra ne;exact h (load_grade x A ne)
    let T : Finset Orb := insert i {a,b}
    have ct : T.card = 3 := by unfold T;rw [Finset.card_insert_of_notMem io];simp [Ne.symm ab]
    have sub : T ⊆ A ∩ U := by simp [Finset.insert_subset_iff,T,ia,iu,aa,bb,ha,hb]
    have low := Finset.card_le_card sub
    have es : A ∩ U = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by have := nt A h;omega)
    obtain ⟨z,za,zo⟩ := Finset.exists_mem_notMem_of_card_lt_card (show T.card < A.card by omega)
    have zu : z ∈ U := (Finset.mem_inter.mp (show z ∈ A ∩ U by rw [es];exact za)).2
    have zi : z ≠ i := fun e => zo (e.symm ▸ Finset.mem_insert_self _ _)
    have zab : z ∉ ({a,b} : Finset Orb) := fun hz => zo (Finset.mem_insert_of_mem hz)
    have az : insert z T = A := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨za,sub.trans Finset.inter_subset_left⟩
      rw [Finset.card_insert_of_notMem zo];omega
    obtain ⟨d,_,dz,td⟩ := wt z zu
    have da := (td A h).mp za
    rw [← az] at da
    have dt := (Finset.mem_insert.mp da).resolve_left dz
    refine ⟨z,Finset.mem_sdiff.mpr ⟨zu,zab⟩,zi,?_⟩
    intro B hB
    have rel := (td B hB).symm
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at dt
    rcases dt with rfl | rfl | rfl
    · exact rel
    · exact (eq B hB).trans rel
    · exact ((eq B hB).trans (tw B hB)).trans rel
  exact ⟨j,Finset.mem_sdiff.mpr ⟨ju,jo⟩,ji,tj⟩

theorem extract_pairs (x : Input) (cover : Covered x) (k : ℕ) (U : Finset Orb)
    (card : U.card = 2*k) (wt : Within x U) (nt : NoThree x U) :
    ∃ f : Fin k × Fin 2 → Orb, Function.Injective f ∧ (∀ i, f i ∈ U) ∧
      ∀ i, Twins x (f (i,0)) (f (i,1)) := by
  induction k generalizing U with
  | zero =>
    refine ⟨fun i => Fin.elim0 i.1, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i.1
    · intro i; exact Fin.elim0 i.1
    · intro i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    obtain ⟨b,hb,ab,tw⟩ := wt a ha
    have incl : ({a,b} : Finset Orb) ⊆ U := by simp [Finset.insert_subset_iff,ha,hb]
    have cr : (U \ {a,b}).card = 2*k := by
      rw [Finset.card_sdiff_of_subset incl,show ({a,b} : Finset Orb).card = 2 by simp [Ne.symm ab]]
      omega
    obtain ⟨g,inj,mem,twins⟩ := ih _ cr (remove x cover U wt nt a b ha hb ab tw)
      (retain x U nt a b ha hb ab tw)
    let e : Fin 2 → Orb := fun t => if t = 0 then a else b
    have ei : Function.Injective e := by
      intro t u
      fin_cases t <;> fin_cases u <;> simp [e,ab,Ne.symm ab]
    have ep (t : Fin 2) : e t ∈ ({a,b} : Finset Orb) := by
      unfold e
      split <;> simp
    have sep (t : Fin 2) (z : Fin k × Fin 2) : e t ≠ g z := by
      intro eq
      exact (Finset.mem_sdiff.mp (mem z)).2 (eq ▸ ep t)
    let f : Fin (k+1) × Fin 2 → Orb := fun z =>
      Fin.cases (motive := fun _ => Orb) (e z.2) (fun i => g (i,z.2)) z.1
    refine ⟨f,?_,?_,?_⟩
    · rintro ⟨i,t⟩ ⟨j,u⟩
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f,Fin.cases_zero,Fin.cases_succ]
      · intro h;rw [ei h]
      · intro h; exact (sep _ _ h).elim
      · intro h; exact (sep _ _ h.symm).elim
      · intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj h)
        rfl
    · rintro ⟨i,t⟩
      cases i using Fin.cases with
      | zero => exact incl (ep t)
      | succ i => exact (Finset.mem_sdiff.mp (mem (i,t))).1
    · intro i
      cases i using Fin.cases with
      | zero => simpa [f,e] using tw
      | succ i => exact twins i

theorem permute (x : Input) (cover : Covered x)
    (twin : ∀ i : Orb, ∃ j : Orb, j ≠ i ∧ Twins x i j) :
    ∃ f : Equiv.Perm Orb, ∀ A : Finset Orb, load x A ≠ 0 → ∀ i : Fin 5,
      f (finProdFinEquiv (i,(0:Fin 2))) ∈ A ↔ f (finProdFinEquiv (i,(1:Fin 2))) ∈ A := by
  have wt : Within x Finset.univ := by
    intro i _
    obtain ⟨j,ne,h⟩ := twin i
    exact ⟨j,Finset.mem_univ _,ne,h⟩
  have nt : NoThree x Finset.univ := by
    intro A h
    have ca : A.card = 4 := by by_contra ne;exact h (load_grade x A ne)
    rw [Finset.inter_univ,ca];decide
  obtain ⟨g,inj,_,tw⟩ := extract_pairs x cover 5 Finset.univ (by rw [Finset.card_univ];rfl) wt nt
  let e : Fin 5 × Fin 2 ≃ Orb := finProdFinEquiv
  let p : Orb → Orb := g ∘ e.symm
  have pi : Function.Injective p := inj.comp e.symm.injective
  refine ⟨Equiv.ofBijective p ⟨pi,Finite.injective_iff_surjective.mp pi⟩,?_⟩
  intro A h i
  change g (e.symm (e (i,0))) ∈ A ↔ g (e.symm (e (i,1))) ∈ A
  rw [e.symm_apply_apply,e.symm_apply_apply]
  exact tw i A h

end RestPair
#check RestPair.retain
#print axioms RestPair.retain
#check RestPair.remove
#print axioms RestPair.remove
#check RestPair.extract_pairs
#print axioms RestPair.extract_pairs
#check RestPair.permute
#print axioms RestPair.permute
