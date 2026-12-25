import Ten.Final
import FreeL.Sharp
noncomputable section
namespace ToPair
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Finset
open PairLift (blade block)
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
open DeletionFock16
/-- A pairing in the given orbital basis, up to arbitrary reordering. -/
def paired (x : Input) (f : Equiv.Perm Orb) : Prop :=
  ∀ A : Finset Orb, load x A ≠ 0 → ∀ i : Fin 5,
   f (finProdFinEquiv (i,(0:Fin 2))) ∈ A ↔ f (finProdFinEquiv (i,(1:Fin 2))) ∈ A

theorem finite_blades : ∀ s : Finset Orb, s.card = 4 →
    (∀ i : Fin 5, finProdFinEquiv (i,(0:Fin 2)) ∈ s ↔ finProdFinEquiv (i,(1:Fin 2)) ∈ s) →
    ∃ k, blade k = s := by decide +kernel

def amp (x : Input) (f : Equiv.Perm Orb) : PairBox.PairAmp :=
  fun k => ‖load x (f.finsetCongr (blade k))‖

theorem magnitudes (x : Input) (f : Equiv.Perm Orb) (hp : paired x f) (s : Finset Orb) :
    ‖load x (f.finsetCongr s)‖ = ‖PairLift.state (amp x f) s‖ := by
  by_cases h : ∃ k, blade k = s
  · obtain ⟨k,rfl⟩ := h
    simp [PairLift.at_blade,amp]
  push Not at h
  rw [PairLift.outside _ _ h, norm_zero]
  apply norm_eq_zero.mpr
  by_contra ne
  have card : s.card = 4 := by
    by_contra nn
    exact ne (load_grade x _ (by simpa using nn))
  obtain ⟨k,hk⟩ := finite_blades s card (fun i => by
    simpa only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply] using hp _ ne i)
  exact h k hk

theorem sg_length (i : Orb) (s : Finset Orb) : ‖sg i s‖ = 1 := by
  have z := congrArg norm (sg_sq i s)
  rw [norm_mul,norm_one] at z
  nlinarith [norm_nonneg (sg i s)]

theorem put_length (u v : Space) (f : Equiv.Perm Orb)
    (h : ∀ s, ‖u (f.finsetCongr s)‖ = ‖v s‖) (i : Orb) (s : Finset Orb) :
    ‖put (f i) u (f.finsetCongr s)‖ = ‖put i v s‖ := by
  simp only [put_at,Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]
  split
  · rw [norm_mul,norm_mul,sg_length,sg_length]
    have e := h (s.erase i)
    rw [Equiv.finsetCongr_apply,Finset.map_erase] at e
    exact congrArg (fun r : ℝ => 1 * r) e
  · rfl


theorem norm_sum_real (x : Input) (f : Equiv.Perm Orb) (i j : Orb) (lt : i < j) :
    (∑ s, ‖phase s * PairLift.state (amp x f) s *
      put i (put j (PairLift.state (amp x f))) sᶜ‖) =
    ‖pair (put i (PairLift.state (amp x f))) (put j (PairLift.state (amp x f)))‖ := by
  let a := amp x f
  have pos (k : Fin 10) : 0 ≤ a k := norm_nonneg _
  have g (k : Fin 10) : 0 ≤ a k * PairLift.get a (PairLift.code i j k) := by
    refine mul_nonneg (pos k) ?_
    cases PairLift.code i j k with
    | none => exact le_rfl
    | some l => exact pos l
  rw [PairLift.sum_on (amp x f) _ (by intro s hs; simp [hs]),PairLift.expanded a i j lt,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun k _ => g k))]
  exact sum_congr rfl fun k _ => by
    rw [PairLift.each a i j k lt, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g k)]

theorem missing_le (x : Input) (f : Equiv.Perm Orb) (hp : paired x f)
    (i j : Orb) (lt : i < j) :
    missing x (f i) (f j) ≤
      ‖pair (put i (PairLift.state (amp x f))) (put j (PairLift.state (amp x f)))‖^2 := by
  rw [missing_sym,missing,CPair.coeff,pair_put,pair_formula]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← norm_sum_real x f i j lt]
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  rw [← f.finsetCongr.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have h : (f.finsetCongr s)ᶜ = f.finsetCongr sᶜ := by
    ext a
    simp only [Equiv.finsetCongr_apply,mem_compl,mem_map_equiv]
  rw [h,norm_mul,norm_mul,norm_mul,norm_mul,phase_norm,phase_norm,
    magnitudes x f hp,put_length _ _ f (put_length _ _ f (magnitudes x f hp) j) i]

/-- Triangle inequality for complex coefficients, including the orientation change. -/
theorem total_le (x : Input) (f : Equiv.Perm Orb) (hp : paired x f) :
    FieldHessian.W x ≤ PairBox.W (amp x f) := by
  let m := fun i j => missing x (f i) (f j)
  have total : ∑ i, ∑ j, m i j = 2*FieldHessian.W x := by
    unfold m
    simp_rw [Equiv.sum_comp f (missing x _)]
    rw [Equiv.sum_comp f (fun i => ∑ j, missing x i j), missing_total]
  have sp (i j : Orb) : m i j = (if i < j then m i j else 0) +
      (if j < i then m j i else 0) := by
    rcases lt_trichotomy i j with u|u|u
    · simp [u,not_lt.mpr u.le]
    · subst j
      simp [m,missing_diag]
    · simp [u,not_lt.mpr u.le,m,missing_sym x (f i) (f j)]
  have split : (∑ i, ∑ j, m i j) = 2*(∑ i, ∑ j with i < j, m i j) := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [sp]
    simp only [sum_add_distrib, sum_filter, two_mul]
    rw [sum_comm (f:=fun i j => if j < i then m j i else 0)]
  have eq : FieldHessian.W x = ∑ i, ∑ j with i < j, m i j := by linarith
  rw [eq,←PairLift.exterior]
  exact sum_le_sum fun i _ => sum_le_sum fun j hj => missing_le x f hp i j (mem_filter.mp hj).2

theorem norm_chart (x : Input) (f : Equiv.Perm Orb) (hp : paired x f) :
    PairBox.Free.N (amp x f) = N x := by
  rw [PairBox.Free.N,← PairLift.norm_sq,N,← load_norm,←load_norm,PairLift.loaded,
     EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,←f.finsetCongr.sum_comp (fun s => ‖load x s‖^2)]
  exact sum_congr rfl fun s _ => by rw [magnitudes x f hp]

theorem occ_chart (x : Input) (f : Equiv.Perm Orb) (hp : paired x f) (i : Orb) :
    t x (f i) = PairBox.degree (amp x f) (block i) := by
  rw [← PairLift.occupation,t,CPair.occ_sum,CPair.occ_sum,←f.finsetCongr.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [magnitudes x f hp]
  simp only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]

theorem feasible (x : Input) (f : Equiv.Perm Orb) (hp : paired x f) (n : N x = 1)
    (dg : Diag x) : PairBox.Free.Feasible (amp x f) := by
  refine ⟨(norm_chart x f hp).trans n,?_⟩
  have two (a : PairBox.PairAmp) : (∑ i, PairBox.degree a (block i)^2) =
      2 * PairBox.Free.D a := by
    simp [PairBox.Free.D,Fin.sum_univ_succ,PairLift.block]
    ring
  unfold Diag at dg
  rw [←Equiv.sum_comp f] at dg
  simp_rw [occ_chart x f hp] at dg
  rw [two] at dg
  linarith

theorem upper_diag (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (h : ∃ f, paired x f) : 972*P₂ x ≤ 89 := by
  obtain ⟨f,hp⟩ := h
  have t := (total_le x f hp).trans (PairBox.Free.boundW _ (feasible x f hp n dg))
  rw [Attack91.score x n p]
  unfold FieldHessian.W at t
  linarith

open scoped InnerProductSpace
open NaturalOrbitals (slot)

theorem separated (x : Input) (f : Equiv.Perm Orb) (hp : paired x f)
    (i j : Orb) (s : Finset Orb) (outside : i ∉ s)
    (hi : load x (insert i s) ≠ 0) (hj : load x (insert j s) ≠ 0) : i = j := by
  by_contra ne
  have E : ∃ k : Orb, k ≠ i ∧ ∀ A : Finset Orb, load x A ≠ 0 → (i ∈ A ↔ k ∈ A) := by
    obtain ⟨i,rfl⟩ := f.surjective i
    obtain ⟨⟨a,u⟩,rfl⟩ := (finProdFinEquiv : (Fin 5 × Fin 2) ≃ Orb).surjective i
    fin_cases u
    · exact ⟨f (finProdFinEquiv (a,(1 : Fin 2))),fun h => by
        have := (finProdFinEquiv : (Fin 5 × Fin 2) ≃ Orb).injective (f.injective h)
        simp at this, fun A h => hp A h a⟩
    · exact ⟨f (finProdFinEquiv (a,(0 : Fin 2))),fun h => by
        have := (finProdFinEquiv : (Fin 5 × Fin 2) ≃ Orb).injective (f.injective h)
        simp at this, fun A h => (hp A h a).symm⟩
  obtain ⟨k,ki,h⟩ := E
  have ks : k ∈ s := (mem_insert.mp ((h _ hi).mp (mem_insert_self _ _))).resolve_left ki
  exact outside ((mem_insert.mp ((h _ hj).mpr (mem_insert_of_mem ks))).resolve_left ne)

/-- Paired support forces every single-orbital transition to be diagonal. -/
theorem diagonal (x : Input) (f : Equiv.Perm Orb) (hp : paired x f)
    (p : P₁ x = 7/54) : Diag x := by
  let g (i j : Orb) := ‖T x (slot i) (slot j)‖^2
  have sum : (∑ i, ∑ j, g i j) = S x := by
    rw [s_trace]
    unfold g
    rw [← slot.sum_comp (fun i => ∑ j, ‖T x i j‖^2)]
    exact sum_congr rfl fun i _ => slot.sum_comp (fun j => ‖T x (slot i) j‖^2)
  have diag (i : Orb) : g i i = t x i ^ 2 := by
    change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => i)‖^2 = _
    rw [CPair.contraction_entry (load x) (load_grade _) i i,inner_self_eq_norm_sq_to_K]
    change ‖(‖take i (load x)‖:ℂ)^2‖^2 = (‖take i (load x)‖^2)^2
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have off (i j : Orb) (ne : i ≠ j) : g i j = 0 := by
    change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => j)‖^2 = 0
    rw [CPair.contraction_entry (load x) (load_grade _) i j]
    suffices h : ⟪take j (load x),take i (load x)⟫_ℂ = 0 by simp [h]
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun s _ => ?_
    rw [take_at,take_at]
    by_cases a : i ∈ s
    · simp [a]
    by_cases b : j ∈ s
    · simp [b]
    by_cases hi : load x (insert i s) = 0
    · simp [a,hi]
    by_cases hj : load x (insert j s) = 0
    · simp [b,hj]
    exact (ne (separated x f hp i j s a hi hj)).elim
  have row (i : Orb) : ∑ j, g i j = t x i ^ 2 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => off i j ne.symm),diag]
  simp_rw [row] at sum
  rw [S_purity,p] at sum
  unfold Diag
  linarith

/-- From support in a permuted five-pair chart to the physical purity bound. -/
theorem upper (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ∃ f, paired x f) : 972*P₂ x ≤ 89 := by
  obtain ⟨f,hp⟩ := h
  exact upper_diag x n p (diagonal x f hp p) ⟨f,hp⟩

/-- The basis is an existential hypothesis, never inferred from stationarity. -/
theorem unitary (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ∃ U : Matrix10, Unitary16.Unitary U ∧ ∃ f, paired (Cut16.move U x) f) :
    972*P₂ x ≤ 89 := by
  obtain ⟨U,hu,h⟩ := h
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu x
  rw [← p2]
  exact upper _ ((Cut16.norm_preserved U hu x).trans n) (p1.trans p) h

theorem tensor_upper (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : p₁ ψ = 7/54)
    (h : ∃ U : Matrix10, Unitary16.Unitary U ∧ ∃ f, paired (Cut16.move U (compress ψ)) f) :
    972*p₂ ψ ≤ 89 := by
  have n : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
    exact unit
  have q : P₁ (compress ψ) = 7/54 := by
    rw [P₁,tensor_compress ψ alt,p]
  have z := unitary (compress ψ) n q h
  rw [P₂,tensor_compress ψ alt] at z
  exact z

end ToPair
#check ToPair.finite_blades
#print axioms ToPair.finite_blades
#check ToPair.magnitudes
#print axioms ToPair.magnitudes
#check ToPair.sg_length
#print axioms ToPair.sg_length
#check ToPair.put_length
#print axioms ToPair.put_length
#check ToPair.norm_sum_real
#print axioms ToPair.norm_sum_real
#check ToPair.missing_le
#print axioms ToPair.missing_le
#check ToPair.total_le
#print axioms ToPair.total_le
#check ToPair.norm_chart
#print axioms ToPair.norm_chart
#check ToPair.occ_chart
#print axioms ToPair.occ_chart
#check ToPair.feasible
#print axioms ToPair.feasible
#check ToPair.upper_diag
#print axioms ToPair.upper_diag
#check ToPair.separated
#print axioms ToPair.separated
#check ToPair.diagonal
#print axioms ToPair.diagonal
#check ToPair.upper
#print axioms ToPair.upper
#check ToPair.unitary
#print axioms ToPair.unitary
#check ToPair.tensor_upper
#print axioms ToPair.tensor_upper
