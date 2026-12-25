import Seven.GramSlack
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset
open NaturalOrbitals (slot)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500
def arms : Fin 6 → Finset Orb :=
  ![{0,1,2,3},{1,4,5,6},{2,4,5,7},{3,6,8,9},{0,4,6,7},{1,5,8,9}]
def amplitude (m : Fin 6) : ℂ :=
  ((Real.sqrt (if m = 0 then 79/144 else 13/144) : ℝ):ℂ)
def adversary : Space := WithLp.toLp 2 fun A => ∑ i, if arms i = A then amplitude i else 0
def witness : Input := Purity16.read adversary
def patch : Finset Orb := {0,1,2,3,4,5,6}

theorem distinctArms : ∀ i j, arms i = arms j ↔ i = j := by decide +kernel

theorem armValue (i : Fin 6) : adversary (arms i) = amplitude i := by
  change (∑ j, if arms j = arms i then amplitude j else 0) = _
  simp [distinctArms]

theorem armOther (A : Finset Orb) (out : ∀ i, arms i ≠ A) : adversary A = 0 := by
  change (∑ j, if arms j = A then amplitude j else 0) = _
  simp [out]

theorem armGrade : grade 4 adversary := by
  have b : ∀ i, (arms i).card = 4 := by decide +kernel
  exact fun A h => armOther A fun i e => h (e ▸ b i)

theorem loadWitness : load witness = adversary := load_read _ armGrade

theorem armSum {K : Type} [AddCommMonoid K] (f : Finset Orb → K)
    (h : ∀ A, adversary A = 0 → f A = 0) : ∑ A, f A = ∑ i, f (arms i) := by
  have inj : Function.Injective arms := fun i j e => (distinctArms i j).mp e
  rw [← sum_subset (subset_univ (univ.image arms)) (by
    intro A _ hs
    exact h A (armOther A fun i e => hs (mem_image.mpr ⟨i,mem_univ _,e⟩))),
    sum_image inj.injOn]

theorem armOff (i j : Orb) (hne : i ≠ j) :
    ⟪take j adversary,take i adversary⟫_ℂ = 0 := by
  have isolated : ∀ k l, ∀ i ∈ arms k, ∀ j ∈ arms l,
      (arms k).erase i = (arms l).erase j → i = j := by decide +kernel
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun A _ => ?_
  rw [take_at,take_at]
  by_cases ai : i ∈ A
  · simp [ai]
  by_cases bj : j ∈ A
  · simp [bj]
  by_cases u : ∀ k, arms k ≠ insert i A
  · simp [armOther _ u]
  by_cases w : ∀ l, arms l ≠ insert j A
  · simp [armOther _ w]
  push Not at u w
  obtain ⟨k,hk⟩ := u
  obtain ⟨l,hl⟩ := w
  exact (hne (isolated k l i (by simp [hk]) j (by simp [hl])
    (by rw [hk,hl,erase_insert ai,erase_insert bj]))).elim

theorem armMass (i : Fin 6) : ‖adversary (arms i)‖^2 =
    if i = 0 then (79:ℝ)/144 else 13/144 := by
  rw [armValue,amplitude,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
  split <;> norm_num

theorem witnessNorm : N witness = 1 := by
  rw [N,← load_norm,loadWitness,EuclideanSpace.norm_sq_eq,armSum _ (by intro A h; simp [h])]
  simp_rw [armMass]
  norm_num [Fin.sum_univ_succ]

theorem witnessDiag : Diag witness := by
  have h (i : Orb) : t witness i = ∑ m, if i ∈ arms m then
      (if m = 0 then (79:ℝ)/144 else 13/144) else 0 := by
    rw [t,loadWitness,CPair.occ_sum,armSum _ (by intro A h; simp [h])]
    simp only [armMass]
  unfold Diag
  simp only [h]
  simp (config := {decide := true}) [Fin.sum_univ_succ,arms]
  norm_num

theorem witnessPurity : P₁ witness = 7/54 := by
  have aux : ∑ i, ∑ j, ‖T witness (slot i) (slot j)‖^2 = S witness := by
    rw [s_trace,← slot.sum_comp (fun i => ∑ j, ‖T witness i j‖^2)]
    exact sum_congr rfl fun i _ => slot.sum_comp (fun j => ‖T witness (slot i) j‖^2)
  have f (i j : Orb) : ‖T witness (slot i) (slot j)‖^2 =
      if i=j then t witness i ^ 2 else 0 := by
    change ‖4 * gamma (tensor (load witness)) 1 (fun _ => i) (fun _ => j)‖^2 = _
    rw [loadWitness,CPair.contraction_entry _ armGrade]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,inner_self_eq_norm_sq_to_K]
      change ‖(‖take i adversary‖:ℂ)^2‖^2 = _
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),t,
        loadWitness,CPair.occ]
    rw [armOff i j h,if_neg h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  simp only [f,sum_ite_eq,mem_univ,if_true] at aux
  rw [witnessDiag,S_purity] at aux
  linarith only [aux]

end Seven
#check Seven.distinctArms
#print axioms Seven.distinctArms
#check Seven.armValue
#print axioms Seven.armValue
#check Seven.armOther
#print axioms Seven.armOther
#check Seven.armGrade
#print axioms Seven.armGrade
#check Seven.loadWitness
#print axioms Seven.loadWitness
#check Seven.armSum
#print axioms Seven.armSum
#check Seven.armOff
#print axioms Seven.armOff
#check Seven.armMass
#print axioms Seven.armMass
#check Seven.witnessNorm
#print axioms Seven.witnessNorm
#check Seven.witnessDiag
#print axioms Seven.witnessDiag
#check Seven.witnessPurity
#print axioms Seven.witnessPurity
