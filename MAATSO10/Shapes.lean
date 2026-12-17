import MAATSO10.Profiles
noncomputable section
namespace MAAT

def key4 (s : Fin 4 → Blade) := (edge s 0 1,edge s 0 2,edge s 0 3)
def shapes : Fin 4 → ℕ × ℕ × ℕ := ![(4,0,0),(3,1,0),(2,2,0),(2,1,1)]

lemma row2 {s : Fin 2 → Blade} (hs : Paired s) :
    edge s 0 1 = 4 := by
  have h0 := edge_sum hs 0
  have h1 := edge_sum hs 1
  simp [Fin.sum_univ_succ,edge_self,edge_sym s 1 0] at h0 h1
  omega

lemma eqEdge2 {s t : Fin 2 → Blade} (hs : Paired s) (ht : Paired t)
    : ∀ i j, edge s i j = edge t i j := by
  have a := row2 hs
  have b := row2 ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [edge_self,edge_sym s 1 0,edge_sym t 1 0] <;> omega

lemma row3 {s : Fin 3 → Blade} (hs : Paired s) :
    edge s 0 1 = 2 ∧ edge s 0 2 = 2 ∧ edge s 1 2 = 2 := by
  have h0 := edge_sum hs 0
  have h1 := edge_sum hs 1
  have h2 := edge_sum hs 2
  simp [Fin.sum_univ_succ,edge_self,edge_sym s 1 0,edge_sym s 2 0,edge_sym s 2 1] at h0 h1 h2
  omega

lemma eqEdge3 {s t : Fin 3 → Blade} (hs : Paired s) (ht : Paired t)
    : ∀ i j, edge s i j = edge t i j := by
  have a := row3 hs
  have b := row3 ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [edge_self,edge_sym s 1 0,edge_sym t 1 0,edge_sym s 2 0,edge_sym t 2 0,edge_sym s 2 1,edge_sym t 2 1] <;> omega

lemma row4 {s : Fin 4 → Blade} (hs : Paired s) :
    edge s 0 1 + edge s 0 2 + edge s 0 3 = 4 ∧
    edge s 0 1 = edge s 2 3 ∧ edge s 0 2 = edge s 1 3 ∧ edge s 0 3 = edge s 1 2 := by
  have h0 := edge_sum hs 0
  have h1 := edge_sum hs 1
  have h2 := edge_sum hs 2
  have h3 := edge_sum hs 3
  simp [Fin.sum_univ_succ,edge_self,edge_sym s 1 0,edge_sym s 2 0,edge_sym s 2 1,edge_sym s 3 0,edge_sym s 3 1,edge_sym s 3 2] at h0 h1 h2 h3
  omega

lemma eqEdge4 {s t : Fin 4 → Blade} (hs : Paired s) (ht : Paired t)
    (hr : key4 s = key4 t) : ∀ i j, edge s i j = edge t i j := by
  have a := row4 hs
  have b := row4 ht
  simp only [key4,Prod.mk.injEq] at hr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [edge_self,edge_sym s 1 0,edge_sym t 1 0,edge_sym s 2 0,edge_sym t 2 0,edge_sym s 2 1,edge_sym t 2 1,edge_sym s 3 0,edge_sym t 3 0,edge_sym s 3 1,edge_sym t 3 1,edge_sym s 3 2,edge_sym t 3 2] <;> omega


lemma sort_edges (f : Fin 4 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ f (σ 2) ≤ f (σ 1) ∧ f (σ 3) ≤ f (σ 2) := by
  have h : (f 2 ≤ f 1 ∧ f 3 ≤ f 2) ∨ (f 3 ≤ f 1 ∧ f 2 ≤ f 3) ∨
      (f 1 ≤ f 2 ∧ f 3 ≤ f 1) ∨ (f 2 ≤ f 3 ∧ f 1 ≤ f 2) ∨
      (f 3 ≤ f 2 ∧ f 1 ≤ f 3) ∨ (f 1 ≤ f 3 ∧ f 2 ≤ f 1) := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨1,rfl,h⟩
  · exact ⟨Equiv.swap 2 3,rfl,h⟩
  · exact ⟨Equiv.swap 1 2,rfl,h⟩
  · exact ⟨Equiv.swap 1 3,rfl,h⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 2 3,rfl,h⟩
  · exact ⟨Equiv.swap 2 3 * Equiv.swap 1 2,rfl,h⟩

lemma classify4 (s : Fin 4 → Blade) (hs : Paired s) :
    ∃ (σ : Equiv.Perm (Fin 4)) (i : Fin 4), key4 (s ∘ σ) = shapes i := by
  obtain ⟨σ,h₀,h₁,h₂⟩ := sort_edges (edge s 0)
  have he (k : Fin 4) : edge (s ∘ σ) 0 k = edge s 0 (σ k) := by
    change edge s (σ 0) (σ k) = _
    rw [h₀]
  refine ⟨σ,?_⟩
  rcases four_patterns (row4 (paired_perm s hs σ)).1 (by rw [he,he]; exact h₁)
    (by rw [he,he]; exact h₂) with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

def representative (n : ℕ) (Q : (Fin n → Blade) → Prop) : Fin n → Blade := by
  classical
  exact if h : ∃ s, Paired s ∧ Q s then h.choose else fun _ => first

lemma representative_spec {n} (Q : (Fin n → Blade) → Prop)
    (h : ∃ s, Paired s ∧ Q s) :
    Paired (representative n Q) ∧ Q (representative n Q) := by
  unfold representative
  rw [dif_pos h]
  exact h.choose_spec

def sample (n : ℕ) := bladeVec ∘ representative n (fun _ => True)
def sample4 (i : Fin 4) := bladeVec ∘ representative 4 (fun s => key4 s = shapes i)

theorem thin_tensor {n : ℕ} (hn : n ≤ 3) (M : TensorD n) (ho : OrthTensor M)
    (hz : M (sample n) = 0) (u : Fin n → Four) : M u = 0 := by
  apply tensor_basis
  by_contra! h
  obtain ⟨s,hs,hh⟩ := paired_entry ho (by omega) h
  have ht := (representative_spec (fun _ => True) ⟨s,hs,trivial⟩).1
  apply hh
  refine paired_transport ho hs ht ?_ hz
  interval_cases n
  · intro i; exact Fin.elim0 i
  · have a := edge_sum hs 0
    simp at a
  · exact eqEdge2 hs ht
  · exact eqEdge3 hs ht

theorem fourth_tensor (M : TensorD 4) (ho : OrthTensor M) (hsym : SymTensor M)
    (hz : ∀ i, M (sample4 i) = 0) (u : Fin 4 → Four) : M u = 0 := by
  apply tensor_basis
  by_contra! h
  obtain ⟨s,hs,hh⟩ := paired_entry ho le_rfl h
  obtain ⟨σ,i,hi⟩ := classify4 s hs
  have ht := representative_spec (fun s => key4 s = shapes i) ⟨_,paired_perm s hs σ,hi⟩
  apply hh
  rw [← hsym σ]
  exact paired_transport ho (paired_perm s hs σ) ht.1
    (eqEdge4 (paired_perm s hs σ) ht.1 (hi.trans ht.2.symm)) (hz i)
end MAAT
