import Ten.Blade
import Ten.Pairs
import Joint.Pairs

/- Use the existing oriented four-blades with a complex leading weight.
   All coordinates are embedded via Purity16.read. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

def phVec (a : ℂ) (b : ℝ) : Fin 10 → ℂ :=
  ![a*b,b,b,b,b,b,b,b,b,b]

def phSpace (a : ℂ) (b : ℝ) : Space :=
  WithLp.toLp 2 fun A => ∑ i, if blade i = A then phVec a b i else 0

def phState (a : ℂ) (b : ℝ) : Input := Purity16.read (phSpace a b)

theorem phAt (a : ℂ) (b : ℝ) (i : Fin 10) :
    phSpace a b (blade i) = phVec a b i := by
  change (∑ j, if blade j = blade i then phVec a b j else 0) = _
  simp [PairLift.inj.eq_iff]

theorem phOutside (a : ℂ) (b : ℝ) (A : Finset Orb)
    (h : ∀ i, blade i ≠ A) : phSpace a b A = 0 := by
  change (∑ j, if blade j = A then phVec a b j else 0) = _
  simp [h]

theorem phGrade (a : ℂ) (b : ℝ) : grade 4 (phSpace a b) := by
  have c : ∀ i, (blade i).card = 4 := by decide +kernel
  exact fun A h => phOutside a b A fun i e => h (e ▸ c i)

theorem phLoaded (a : ℂ) (b : ℝ) : load (phState a b) = phSpace a b :=
  load_read _ (phGrade a b)

theorem phSum {K : Type} [AddCommMonoid K] (a : ℂ) (b : ℝ) (f : Finset Orb → K)
    (h : ∀ A, phSpace a b A = 0 → f A = 0) : ∑ A, f A = ∑ i, f (blade i) := by
  rw [← sum_subset (subset_univ (univ.image blade)) (by
    intro A _ hs
    exact h A (phOutside a b A fun i e => hs (mem_image.mpr ⟨i,mem_univ _,e⟩))),
    sum_image PairLift.inj.injOn]

theorem phOff (a : ℂ) (b : ℝ) (i j : Orb) (hne : i ≠ j) :
    ⟪take j (phSpace a b),take i (phSpace a b)⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun A _ => ?_
  rw [take_at,take_at]
  by_cases ai : i ∈ A
  · simp [ai]
  by_cases bj : j ∈ A
  · simp [bj]
  by_cases u : ∀ k, blade k ≠ insert i A
  · simp [phOutside a b _ u]
  by_cases v : ∀ l, blade l ≠ insert j A
  · simp [phOutside a b _ v]
  push Not at u v
  obtain ⟨k,hk⟩ := u
  obtain ⟨l,hl⟩ := v
  exact (hne (isolated k l i (by simp [hk]) j (by simp [hl])
    (by rw [hk,hl,erase_insert ai,erase_insert bj]))).elim

theorem phSquares (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (A : Finset Orb) :
    ‖phSpace a b A‖^2 = ‖PairLift.state (EndpointAudit.vec 3 b) A‖^2 := by
  by_cases u : ∀ i, blade i ≠ A
  · simp [phOutside a b _ u,PairLift.outside _ _ u]
  push Not at u
  obtain ⟨i,rfl⟩ := u
  rw [phAt,PairLift.at_blade]
  fin_cases i <;> simp [phVec,EndpointAudit.vec,mul_pow,ha]
  norm_num

theorem phTrace (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (i : Orb) :
    t (phState a b) i = PairBox.degree (EndpointAudit.vec 3 b) (block i) := by
  rw [t,phLoaded,← PairLift.occupation,CPair.occ_sum,CPair.occ_sum]
  simp only [phSquares a b ha]

theorem phData (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18) :
    N (phState a b) = 1 ∧ P₁ (phState a b) = 7/54 := by
  obtain ⟨⟨n,p,_⟩,_⟩ := EndpointAudit.signed 3 b (by norm_num) hb
  refine ⟨?_,?_⟩
  · rw [N,← load_norm,phLoaded,EuclideanSpace.norm_sq_eq]
    simp only [phSquares a b ha]
    rw [← EuclideanSpace.norm_sq_eq,← PairLift.loaded,load_norm,n]
  · have eq : gamma (tensor (load (phState a b))) 1 =
        gamma (tensor (load (PairLift.lift (EndpointAudit.vec 3 b)))) 1 := by
      ext i j : 1
      obtain ⟨i,rfl⟩ := NaturalOrbitals.slot.surjective i
      obtain ⟨j,rfl⟩ := NaturalOrbitals.slot.surjective j
      apply mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0)
      change 4 * gamma (tensor (load (phState a b))) 1 (fun _ => i) (fun _ => j) =
        4 * gamma (tensor (load (PairLift.lift (EndpointAudit.vec 3 b)))) 1 (fun _ => i) (fun _ => j)
      rw [PairLift.entry,phLoaded,CPair.contraction_entry _ (phGrade a b)]
      split
      next h =>
        subst j
        have m := phTrace a b ha i
        rw [t,phLoaded,CPair.occ] at m
        rw [inner_self_eq_norm_sq_to_K,← m]
        simp
      next h => exact phOff a b i j h
    unfold P₁ p₁ purity at p ⊢
    rw [eq,p]

end Ten
#check Ten.phAt
#print axioms Ten.phAt
#check Ten.phOutside
#print axioms Ten.phOutside
#check Ten.phGrade
#print axioms Ten.phGrade
#check Ten.phLoaded
#print axioms Ten.phLoaded
#check Ten.phSum
#print axioms Ten.phSum
#check Ten.phOff
#print axioms Ten.phOff
#check Ten.phSquares
#print axioms Ten.phSquares
#check Ten.phTrace
#print axioms Ten.phTrace
#check Ten.phData
#print axioms Ten.phData
