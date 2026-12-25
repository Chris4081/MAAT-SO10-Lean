import EvenControl

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def member (f : Equiv.Perm Orb) (i : Fin 5) (k : Fin 210) :=
  agree (f (finProdFinEquiv (i,(0:Fin 2)))) (f (finProdFinEquiv (i,(1:Fin 2)))) k

theorem pair_coords (x : Input) (f : Equiv.Perm Orb) :
    ToPair.paired x f ↔ ∀ k, x k ≠ 0 → ∀ i, member f i k := by
  constructor
  · intro p k e
    have d : load x (numbering k).val ≠ 0 := by rwa [load_at,Equiv.symm_apply_apply]
    exact p _ d
  intro p A e i
  have hc : A.card = 4 := by by_contra v;exact e (load_grade _ _ v)
  rw [load_at x (⟨A,hc⟩ : Purity16.Blade)] at e
  have h := p _ e i
  rw [member,agree,Equiv.apply_symm_apply] at h
  exact h

theorem filter_chart (x : Input) (n : N x = 1) (f : Equiv.Perm Orb)
    (L : Finset (Fin 5)) : ∃ y : Input, N y ≤ 1 ∧
      (∀ k, y k ≠ 0 → ∀ i ∈ L, member f i k) ∧
      (∀ k, (∀ i ∈ L, member f i k) → y k = x k) ∧
      |S x-S y| ≤ 16*(1-N y) ∧ |W x-W y| ≤ 16*(1-N y) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨x,n.le,by simp,by simp,by simp [n],by simp [n]⟩
  | @insert i L _ ih =>
    obtain ⟨y,ny,w,r,s,t⟩ := ih
    let a := f (finProdFinEquiv (i,(0:Fin 2)))
    let b := f (finProdFinEquiv (i,(1:Fin 2)))
    have ne : a ≠ b := fun k => (by decide : (0:Fin 2) ≠ 1)
      (congrArg Prod.snd ((finProdFinEquiv : (Fin 5 × Fin 2) ≃ Orb).injective (f.injective k)))
    let z := keep a b y
    have nz : N z ≤ N y := by
      have g : N z + N (dropOdd a b y) = N y := split_norm _ _ _
      linarith only [g,n_nonneg (dropOdd a b y)]
    refine ⟨z,nz.trans ny,?_,?_,?_,?_⟩
    · intro k e j hj
      have e1 : agree a b k := by by_contra h;exact e (by simp [z,keep,h])
      rcases Finset.mem_insert.mp hj with h|h
      · subst j;exact e1
      exact w k (by simpa [z,keep,e1] using e) j h
    · intro k h
      have e1 : agree a b k := h i (Finset.mem_insert_self _ _)
      rw [show z k = y k from if_pos e1]
      exact r k (fun j u => h j (Finset.mem_insert_of_mem u))
    · have l : |S y-S z| ≤ 16*(N y-N z) :=
        keep_error S S_safe (fun v i j d => (invariance v i j d).1) y ny a b ne
      linarith only [abs_sub_le (S x) (S y) (S z),s,l]
    · have l : |W y-W z| ≤ 16*(N y-N z) :=
        keep_error W W_safe (fun v i j d => (invariance v i j d).2) y ny a b ne
      linarith only [abs_sub_le (W x) (W y) (W z),t,l]

theorem complete_chart (x : Input) (n : N x = 1) (f : Equiv.Perm Orb)
    (m : ℝ) (mp : 0 ≤ m) (p : ToPair.paired (heavy x m) f) :
    ∃ z : Input, ToPair.paired z f ∧ N z ≤ 1 ∧ 1-N z ≤ 210*m ∧
      |S x-S z| ≤ 16*(1-N z) ∧ |W x-W z| ≤ 16*(1-N z) := by
  obtain ⟨z,nz,v,b,s,w⟩ := filter_chart x n f Finset.univ
  have paired : ToPair.paired z f :=
    (pair_coords z f).mpr fun k hk i => v k hk i (Finset.mem_univ _)
  have lower : N (heavy x m) ≤ N z := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : heavy x m k = 0
    · simp [h]
    have e : m < ‖x k‖^2 := by by_contra e;exact h (if_neg e)
    rw [b k (fun i _ => (pair_coords _ _).mp p k h i),heavy,if_pos e]
  exact ⟨z,paired,nz,by linarith only [n,lossless x m,discarded x m mp,lower],s,w⟩

end BasisF
#check BasisF.pair_coords
#print axioms BasisF.pair_coords
#check BasisF.filter_chart
#print axioms BasisF.filter_chart
#check BasisF.complete_chart
#print axioms BasisF.complete_chart
