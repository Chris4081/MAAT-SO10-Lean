import Orbit89.Stability

/- Rotate all six lower orbitals by a common phase z. The reference
   overlap is quadratic in t=z². Four equally spaced choices of t
   control all three projections simultaneously. -/
noncomputable section
namespace Better
open Purity16 Paper16 PairLift Orbit89 Orbit16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

def lowerPhase (z : ℂ) (i : Orb) := if 4 ≤ i.val then z else 1

def lowerMatrix (z : ℂ) : Matrix10 :=
  fun i j => if i = j then lowerPhase z i else 0

theorem lowerUnitary (z : ℂ) (hz : ‖z‖ = 1) : Unitary16.Unitary (lowerMatrix z) := by
  intro i j
  rw [sum_eq_single i]
  · have h : ‖lowerPhase z i‖ = 1 := by unfold lowerPhase; split <;> simp [hz]
    simp [lowerMatrix,Complex.conj_mul',h]
  · intro k _ h
    simp [lowerMatrix,h]
  · simp

theorem lowerTensor (z : ℂ) (ψ : State) (v : Four) :
    Unitary16.act (lowerMatrix z) ψ v = (∏ i, lowerPhase z (v i)) * ψ v := by
  rw [Unitary16.act,sum_eq_single v]
  · simp [lowerMatrix]
  · intro w _ ne
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := not_forall.mp (fun h => ne (funext h).symm)
    rw [prod_eq_zero (mem_univ i) (show lowerMatrix z (v i) (w i) = 0 from if_neg hi),zero_mul]
  · simp

def countLower (s : Finset Orb) := (s.filter fun i => 4 ≤ i.val).card

theorem lowerBlade (z : ℂ) (x : Input) (s : Blade) :
    load (Cut16.move (lowerMatrix z) x) s.val = z ^ countLower s.val * load x s.val := by
  have mono : StrictMono (labels s) := (s.val.orderEmbOfFin s.property).strictMono
  have eq : (∏ i, lowerPhase z (labels s i)) = z ^ countLower s.val := by
    calc
      _ = ∏ j ∈ supp (labels s), lowerPhase z j := by
        rw [supp,prod_image mono.injective.injOn]
      _ = _ := by
        rw [supp_labels]
        simp only [lowerPhase,← prod_filter,prod_const,countLower]
  have h := congrFun (Cut16.transform (lowerMatrix z) x) (labels s)
  rw [lowerTensor,eq,tensor,tensor,sorted_orient _ mono,supp_labels,one_mul,one_mul] at h
  have hn : (Real.sqrt 24 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
  rw [← mul_div_assoc,div_left_inj' hn] at h
  exact h

def bladeTerm (x : Input) (i : Fin 10) :=
  conj (load starState (blade i)) * load x (blade i)

def linearBlock (x : Input) :=
  ∑ i : Fin 10, if countLower (blade i) = 2 then bladeTerm x i else 0

def squareBlock (x : Input) :=
  ∑ i : Fin 10, if countLower (blade i) = 4 then bladeTerm x i else 0

theorem cycle_overlap (x : Input) (z : ℂ) :
    ⟪load starState,load (Cut16.move (lowerMatrix z) x)⟫_ℂ =
      bladeTerm x 0 + z^2 * linearBlock x + (z^2)^2 * squareBlock x := by
  let f (s : Finset Orb) := conj (load starState s) * load (Cut16.move (lowerMatrix z) x) s
  have reduce : (∑ s, f s) = ∑ i, f (blade i) := by
    apply sum_on (EndpointAudit.vec 3 (Real.sqrt (1/18)))
    intro s h
    simp only [f,starState,loaded,h,map_zero,zero_mul]
  have table : ∀ i, countLower (blade i) = (if i=0 then 0 else if i.val < 7 then 2 else 4) :=
    by decide +kernel
  have entry (i : Fin 10) : f (blade i) =
      (if i = 0 then bladeTerm x i else 0) +
      z^2 * (if countLower (blade i) = 2 then bladeTerm x i else 0) +
      (z^2)^2 * (if countLower (blade i) = 4 then bladeTerm x i else 0) := by
    have card : (blade i).card = 4 := by revert i; decide +kernel
    have g := lowerBlade z x ⟨blade i,card⟩
    change load (Cut16.move (lowerMatrix z) x) (blade i) =
      z ^ countLower (blade i) * load x (blade i) at g
    simp only [f,g,bladeTerm,table]
    split_ifs <;> first | contradiction | omega | ring
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,mul_comm (load (Cut16.move (lowerMatrix z) x) _)]
  change (∑ s, f s) = _
  rw [reduce]
  simp only [entry,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true,
    linearBlock,squareBlock]

theorem cycle_mass (x : Input) :
    ‖bladeTerm x 0‖^2 = mass first (load x) 0 / 2 := by
  have b : Slices16.join univ ∅ = blade 0 := by decide +kernel
  have u (v : Input) : mass first (load v) 0 = ‖load v (blade 0)‖^2 := by
    rw [Fields16.massA (load_grade _)]
    change ‖load v (Slices16.join univ ∅)‖^2 = _
    rw [b]
  have a : mass first (load starState) 0 = 1/2 := star_data.1.2.2.2.2.2.1
  rw [bladeTerm,norm_mul,mul_pow,Complex.norm_conj,← u,← u,a]
  ring


theorem phase_score (a b c : ℂ) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖a‖^2 + ‖b‖^2 + ‖c‖^2 ≤ ‖a+t*b+t^2*c‖^2 := by
  have two (u v : ℂ) :
      ‖u+v‖^2 + ‖u-v‖^2 = 2*‖u‖^2 + 2*‖v‖^2 := by
    rw [norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]; ring
  by_contra! h
  have p := h 1 norm_one
  have m := h (-1) (by simp)
  have i := h Complex.I Complex.norm_I
  have j := h (-Complex.I) (by simp)
  rw [show a + 1*b + 1^2*c = (a+c)+b by ring] at p
  rw [show a + (-1)*b + (-1)^2*c = (a+c)-b by ring] at m
  rw [show a + Complex.I*b + Complex.I^2*c = (a-c)+Complex.I*b by rw [Complex.I_sq];ring] at i
  rw [show a + (-Complex.I)*b + (-Complex.I)^2*c = (a-c)-Complex.I*b by
    rw [neg_sq,Complex.I_sq];ring] at j
  have q := two (a-c) (Complex.I*b)
  rw [norm_mul,Complex.norm_I,one_mul] at q
  linarith only [p,m,i,j,two (a+c) b,two a c,q]

theorem cycle_full (x : Input) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      mass first (load x) 0 / 2 + ‖linearBlock x‖^2 + ‖squareBlock x‖^2 ≤
        ‖⟪load starState,load (Cut16.move U x)⟫_ℂ‖^2 := by
  obtain ⟨t,nt,h⟩ := phase_score (bladeTerm x 0) (linearBlock x) (squareBlock x)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < 2 by decide)
  have n : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (show 2 ≠ 0 by decide)).mp
    rw [← norm_pow,hz,nt,one_pow]
  refine ⟨_,lowerUnitary z n,?_⟩
  rw [cycle_overlap,hz,← cycle_mass]
  exact h

theorem cycle (x : Input) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ mass first (load x) 0 / 2 ≤
      ‖⟪load starState,load (Cut16.move U x)⟫_ℂ‖^2 := by
  obtain ⟨U,hu,h⟩ := cycle_full x
  exact ⟨U,hu,by linarith only [h,sq_nonneg ‖linearBlock x‖,sq_nonneg ‖squareBlock x‖]⟩

end Better
#check Better.lowerUnitary
#print axioms Better.lowerUnitary
#check Better.lowerTensor
#print axioms Better.lowerTensor
#check Better.lowerBlade
#print axioms Better.lowerBlade
#check Better.cycle_overlap
#print axioms Better.cycle_overlap
#check Better.cycle_mass
#print axioms Better.cycle_mass
#check Better.phase_score
#print axioms Better.phase_score
#check Better.cycle_full
#print axioms Better.cycle_full
#check Better.cycle
#print axioms Better.cycle
