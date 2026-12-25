import SingleTag
import SingleFree
import SingleWedge
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

def Meet (x : Input) (k : ℕ) := ∃ A B : Blade,
  load x A ≠ 0 ∧ load x B ≠ 0 ∧ (A ∩ B).card = k

theorem no_one (x : Input) (h : ¬ Meet x 1) : NoOne (supp x) :=
  fun A ha B hb u => h ⟨A,B,(on _ _).mp ha,(on _ _).mp hb,u⟩

/-- No purity, diagonalization, or stationarity assumption. -/
theorem norm_cap (x : Input) (n : N x = 1) (h : ¬ Meet x 1) (t : Meet x 3) :
    W x ≤ 1 := by
  obtain ⟨X,Y,a,b,c⟩ := t
  obtain ⟨D,i,j,s⟩ := seed (four x) ((on _ _).mpr a) ((on _ _).mpr b) c
  apply (wedge x).trans
  by_cases u : Free (supp x)
  · exact simple x n u
  exact colored x n (no_one x h) s u

theorem cap85 (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ¬ Meet x 1) (t : Meet x 3) : 972*P₂ x ≤ 85 := by
  have e : 972*P₂ x = 58+27*W x := Attack91.score x n p
  linarith only [e,norm_cap x n h t]

theorem even_above (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ¬ Meet x 1) (q : 85 < 972*P₂ x) : EvenSupport x := by
  intro X Y a b
  have l : (X ∩ Y).card ≠ 1 := fun v => h ⟨X,Y,a,b,v⟩
  have r : (X ∩ Y).card ≠ 3 := fun v => q.not_ge (cap85 x n p h ⟨X,Y,a,b,v⟩)
  have c : (X ∩ Y).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans
    (four x _ ((on _ _).mpr a)).le
  omega

theorem no_single_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ¬ Meet x 1) : 972*P₂ x ≤ 89 := by
  by_contra! hi
  exact hi.not_ge (even_bound x n p (even_above x n p h (by linarith only [hi])))

theorem rigidity (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (h : ¬ Meet x 1) (q : 89 ≤ 972*P₂ x) :
    972*P₂ x = 89 ∧ EvenSupport x ∧ ∃ f, ToPair.paired x f := by
  have e := even_above x n p h (by linarith only [q])
  exact ⟨le_antisymm (even_bound x n p e) q,e,match_cover x n p q e⟩

theorem transport (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (U : Matrix10) (hu : Unitary16.Unitary U) :
    let x := Cut16.move U (compress ψ)
    N x = 1 ∧ P₁ x = 7/54 ∧ P₂ x = p₂ ψ := by
  intro x
  have nx : N x = 1 := by
    rw [show N x = N (compress ψ) from Cut16.norm_preserved U hu _,
      N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ x = 7/54 := by
    rw [show P₁ x = P₁ (compress ψ) from (Cut16.unchanged U hu _).1,P₁,tensor_compress ψ alt,p]
  refine ⟨nx,px,?_⟩
  rw [show P₂ x = P₂ (compress ψ) from (Cut16.unchanged U hu _).2,P₂,tensor_compress ψ alt]

theorem tensor85 (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (U : Matrix10) (hu : Unitary16.Unitary U)
    (h : ¬ Meet (Cut16.move U (compress ψ)) 1) (t : Meet (Cut16.move U (compress ψ)) 3) :
    972*p₂ ψ ≤ 85 := by
  obtain ⟨nx,px,e⟩ := transport ψ alt n p U hu
  rw [←e]
  exact cap85 _ nx px h t

theorem tensor_one (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (hi : 89 < 972*p₂ ψ) (U : Matrix10) (hu : Unitary16.Unitary U) :
    let x := Cut16.move U (compress ψ)
    ∃ A B : Finset Orb, load x A ≠ 0 ∧ load x B ≠ 0 ∧ (A ∩ B).card = 1 := by
  obtain ⟨nx,px,e⟩ := transport ψ alt n p U hu
  intro x
  change Meet x 1
  by_contra h
  have b := no_single_bound x nx px h
  rw [e] at b
  exact hi.not_ge b

theorem tensor_rigid (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (hi : 89 ≤ 972*p₂ ψ) (U : Matrix10) (hu : Unitary16.Unitary U)
    (h : ¬ Meet (Cut16.move U (compress ψ)) 1) :
    972*p₂ ψ = 89 ∧ ∃ f, ToPair.paired (Cut16.move U (compress ψ)) f := by
  obtain ⟨nx,px,e⟩ := transport ψ alt n p U hu
  rw [←e] at hi ⊢
  have u := rigidity _ nx px h hi
  exact ⟨u.1,u.2.2⟩

theorem attained_max :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ ¬ Meet (compress ψ) 1 ∧ p₂ ψ = q} (89/972) := by
  constructor
  · have no : ¬ Meet starState 1 := by
      rintro ⟨A,B,a,b,h⟩
      have z := star_even A B a b
      rw [h] at z
      norm_num at z
    refine ⟨tensor (load starState),tensor_alt _,(tensor_norm _ (load_grade _)).trans
      ((load_norm _).trans star_data.1.1),star_data.1.2.1,?_,?_⟩
    · rwa [compress_tensor]
    · change P₂ starState = 89/972
      linarith only [star_data.2]
  · rintro q ⟨ψ,alt,n,p,h,rfl⟩
    have nx : N (compress ψ) = 1 := by
      rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
    have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
    have z := no_single_bound _ nx px h
    rw [P₂,tensor_compress ψ alt] at z
    linarith only [z]

theorem tensor_wedge (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (U : Matrix10) (hu : Unitary16.Unitary U)
    (h : ¬ Meet (Cut16.move U (compress ψ)) 1) (t : Meet (Cut16.move U (compress ψ)) 3) :
    W (Cut16.move U (compress ψ)) ≤ 1 := by
  apply norm_cap _ _ h t
  rw [N,Cut16.norm_preserved U hu _,
      ← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
  exact n

end Single
#check Single.no_one
#print axioms Single.no_one
#check Single.norm_cap
#print axioms Single.norm_cap
#check Single.cap85
#print axioms Single.cap85
#check Single.even_above
#print axioms Single.even_above
#check Single.no_single_bound
#print axioms Single.no_single_bound
#check Single.rigidity
#print axioms Single.rigidity
#check Single.transport
#print axioms Single.transport
#check Single.tensor85
#print axioms Single.tensor85
#check Single.tensor_one
#print axioms Single.tensor_one
#check Single.tensor_rigid
#print axioms Single.tensor_rigid
#check Single.attained_max
#print axioms Single.attained_max
#check Single.tensor_wedge
#print axioms Single.tensor_wedge
