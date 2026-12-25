import MarginCut
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


def prune (g : Mask) (A : Tile) : Mask := fun i =>
  g i ∧ (A ∩ (numbering i).val).card ≠ 1

theorem shrink (x : Input) (g : Mask) (A B : Tile)
    (b : load (stay x (prune g A)) B ≠ 0) :
    load (stay x g) B ≠ 0 ∧ (A ∩ B).card ≠ 1 := by
  have t : B.card = 4 := by by_contra v;exact b (load_grade _ _ v)
  rw [load_at _ (⟨B,t⟩ : Purity16.Blade)] at b ⊢
  unfold stay at b ⊢
  split at b
  · rename_i h
    rw [if_pos h.1]
    have e := h.2
    rw [Equiv.apply_symm_apply] at e
    exact ⟨b,e⟩
  contradiction

theorem core (x : Input) (n : N x = 1) (D : ℝ) (dl : D < 1)
    (p : Protected x D) (g : Mask) (d : N (gone x g) ≤ D) (clean : ¬ Meet (stay x g) 1) :
    ∃ y : Input, N y = 1 ∧ 1 < W y ∧ ¬ Meet y 1 ∧
       ∀ A, load y A ≠ 0 ↔ load (stay x g) A ≠ 0 := by
  have eq := (conserve x g).trans n
  have nn : 0 ≤ N (gone x g) := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨y,ny,same,w,_⟩ := scaled (stay x g) (by linarith only [eq,d,dl]) (by linarith only [eq,nn])
  refine ⟨y,ny,(p g d).trans_le w,?_,same⟩
  rintro ⟨A,B,a,b,h⟩
  exact clean ⟨A,B,(same A).mp a,(same B).mp b,h⟩

theorem all_lost (x : Input) (n : N x = 1) (D : ℝ) (dl : D < 1)
    (p : Protected x D) (g : Mask) (clean : ¬ Meet (stay x g) 1)
    (f : Equiv.Perm Orb) (fp : ToPair.paired (stay x g) f) (k : Fin 210)
    (bad : ¬ ∀ i, member f i k) :
    D < N (gone x (prune g (numbering k).val)) := by
  by_contra! h
  let A := (numbering k).val
  have c : ¬ Meet (stay x (prune g A)) 1 := by
    rintro ⟨B,C,b,e,q⟩
    exact clean ⟨B,C,(shrink x g A B b).1,(shrink x g A C e).1,q⟩
  obtain ⟨y,ny,w,cy,s⟩ := core x n D dl p (prune g A) h c
  have py : ToPair.paired y f := fun B b => fp B (shrink x g A B ((s B).mp b)).1
  obtain ⟨B,b,e⟩ := LinearF.witness y ny w cy f py k bad
  exact (shrink x g A B ((s B).mp b)).2 e

theorem pay_nn (x y : Input) (A B : Tile) : 0 ≤ pay x y A B := by
  unfold pay;split
  · exact one_nonneg _ _
  exact le_rfl

theorem paid_row (x : Input) (g : Mask) (k : Fin 210)
    (h : load (stay x g) (numbering k).val = 0) :
    ‖x k‖^2 * (N (gone x (prune g (numbering k).val)) - N (gone x g)) ≤
      ∑ B, pay x (stay x g) (numbering k).val B := by
  let A := (numbering k).val
  let c := pay x (stay x g) A
  let m (i : Fin 210) := (numbering i).val
  have inj : Set.InjOn m (univ : Finset (Fin 210)) :=
    fun _ _ _ _ e => numbering.injective (Subtype.ext e)
  have cut : ∑ i, c (m i) ≤ ∑ B, c B := by
    rw [←sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ => pay_nn _ _ _ _
  apply le_trans _ cut
  rw [N,N,←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases t : g i ∧ (A ∩ m i).card = 1 ∧ x i ≠ 0
  · have u : ¬ prune g A i := fun z => z.2 t.2.1
    have q : load (stay x g) (m i) ≠ 0 := by
      unfold m
      rw [load_at,Equiv.symm_apply_apply,stay,if_pos t.1]
      exact t.2.2
    change ‖x k‖^2 * (‖gone x (prune g A) i‖^2 - ‖gone x g i‖^2) ≤ pay x (stay x g) A (m i)
    rw [pay,if_pos ⟨h,q⟩,Single.term,if_pos t.2.1]
    simp only [A,m,load_at,Equiv.symm_apply_apply]
    change ‖x k‖^2 * (‖gone x (prune g A) i‖^2 - ‖gone x g i‖^2) ≤ _
    simp [gone,u,t.1]
  have e : gone x (prune g A) i = gone x g i := by
    by_cases v : g i
    · by_cases s : (A ∩ m i).card = 1
      · have a : x i = 0 := by by_contra b;exact t ⟨v,s,b⟩
        simp [gone,a]
      have a : prune g A i := ⟨v,s⟩
      simp [gone,a,v]
    have a : ¬ prune g A i := fun z => v z.1
    simp [gone,a,v]
  change ‖x k‖^2 * (‖gone x (prune g A) i‖^2 - ‖gone x g i‖^2) ≤ _
  rw [e,sub_self,mul_zero]
  exact pay_nn _ _ _ _

end Audit
#check Audit.shrink
#print axioms Audit.shrink
#check Audit.core
#print axioms Audit.core
#check Audit.all_lost
#print axioms Audit.all_lost
#check Audit.pay_nn
#print axioms Audit.pay_nn
#check Audit.paid_row
#print axioms Audit.paid_row
