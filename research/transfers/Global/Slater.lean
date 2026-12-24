import Affine.Bound

/-! Characterization of the Slater endpoint by subspace concentration
    and the trace-one marginal. -/
noncomputable section
namespace Slater
open Fock16 Finset Purity16 Paper16 CPair NaturalOrbitals
set_option maxHeartbeats 3200000

def blade : Finset Orb := {0,1,2,3}

def SlaterOrbit (x : Input) : Prop :=
  ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    ∀ s : Finset Orb, s ≠ blade → load (Cut16.move U x) s = 0

/-- Diagonal occupations are lower bounds on the purity in any frame. -/
theorem diag_lower (x : Input) : ∑ i, occ (load x) i ^ 2 ≤ 16 * P₁ x := by
  let ψ := tensor (load x)
  let A := gamma ψ 1
  have H (i : Orb) : occ (load x) i ^ 2 ≤ 16 * ∑ j, ‖A (slot i) j‖^2 := by
    rw [occ_diagonal _ (load_grade x)]
    change (4 * (A (slot i) (slot i)).re)^2 ≤ _
    have a := single_le_sum (f:=fun j => ‖A (slot i) j‖^2)
      (fun j _ => sq_nonneg _) (mem_univ (slot i))
    have b := Complex.sq_norm (A (slot i) (slot i))
    rw [Complex.normSq_apply] at b
    nlinarith only [a,b,sq_nonneg (A (slot i) (slot i)).im]
  have sumh := sum_le_sum (s:=univ) (fun i _ => H i)
  rw [← Finset.mul_sum,slot.sum_comp (fun i => ∑ j, ‖A i j‖^2)] at sumh
  rw [P₁,p₁,purity,trace_hs,Complex.ofReal_re]
  exact sumh

theorem upper (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) : P₁ x ≤ 1/4 := by
  obtain ⟨U,_,_,_,_,bound,tr,tr2,_⟩ := data x unit
  let y := load (Cut16.move U x)
  have f (i : Orb) : occ y i ^ 2 ≤ occ y i := by
    rw [sq]; exact mul_le_of_le_one_right (bound i).1 (bound i).2
  have h := sum_le_sum (s:=univ) (fun i _ => f i)
  unfold y at h
  rw [tr,tr2] at h
  linarith only [h]

theorem vanish (x : Purity16.Space) (i : Orb) (hi : occ x i = 0)
    (s : Finset Orb) (hs : i ∈ s) : x s = 0 := by
  rw [occ_sum] at hi
  have h := single_le_sum (f:=fun t : Finset Orb => if i ∈ t then ‖x t‖^2 else 0)
    (fun t _ => by dsimp only; split <;> positivity) (mem_univ s)
  dsimp only at h
  rw [if_pos hs,hi] at h
  exact norm_eq_zero.mp (by nlinarith only [h])

theorem support {x : Purity16.Space} (hx : grade 4 x) (anti : Antitone (occ x))
    (bounds : ∀ i, occ x i ∈ Set.Icc (0:ℝ) 1) (tr : ∑ i, occ x i = 4)
    (tr2 : ∑ i, occ x i ^ 2 = 4) :
    ∀ s : Finset Orb, s ≠ blade → x s = 0 := by
  have diff (i : Orb) : 0 ≤ occ x i - occ x i ^ 2 := by
    rw [sub_nonneg, sq]; exact mul_le_of_le_one_right (bounds i).1 (bounds i).2
  have bin (i : Orb) : occ x i = 0 ∨ occ x i = 1 := by
    have H := single_le_sum (f:=fun j => occ x j - occ x j ^ 2)
      (fun j _ => diff j) (mem_univ i)
    rw [sum_sub_distrib,tr,tr2] at H
    have eq : occ x i * (occ x i - 1) = 0 := by nlinarith only [H,diff i]
    simpa only [sub_eq_zero] using mul_eq_zero.mp eq
  have h4 : occ x 4 = 0 := by
    rcases bin 4 with h|h
    · exact h
    have h5 : ∑ i ∈ ({0,1,2,3,4} : Finset Orb), (1:ℝ) ≤ ∑ i, occ x i := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ({0,1,2,3,4} : Finset Orb))
        (fun i _ _ => (bounds i).1))
      apply sum_le_sum
      intro i hi
      rw [← h]
      exact anti (show i ≤ 4 from by simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [tr,sum_const,show ({0,1,2,3,4} : Finset Orb).card = 5 by decide] at h5
    norm_num at h5
  intro s ne
  by_cases hs : s.card = 4
  · have a : ¬ s ⊆ blade := fun h =>
      ne (eq_of_subset_of_card_le h (by rw [hs]; decide))
    obtain ⟨i,hi,hb⟩ := not_subset.mp a
    have ge : (4 : Orb) ≤ i := by fin_cases i <;> first | decide | contradiction
    exact vanish x i (le_antisymm ((anti ge).trans h4.le) (bounds i).1) s hi
  exact hx _ hs

theorem blade_occupations (y : Purity16.Space) (n : ‖y‖^2 = 1)
    (h : ∀ s, s ≠ blade → y s = 0) : ∑ i, occ y i ^ 2 = 4 := by
  have eq : ‖y blade‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_eq_single blade] at n
    · exact n
    · intro s _ ne; simp [h s ne]
    · simp
  have o (i : Orb) : occ y i ^ 2 = if i ∈ blade then 1 else 0 := by
    rw [occ_sum,sum_eq_single blade]
    · rw [eq]; split <;> norm_num
    · intro s _ ne; simp [h s ne]
    · simp
  have m : ∑ i, occ y i ^ 2 = 4 := by
    rw [sum_congr rfl fun i _ => o i,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter,sum_const,show blade.card = 4 by decide]
    norm_num
  exact m

theorem orbit_iff (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) :
    P₁ x = 1/4 ↔ SlaterOrbit x := by
  constructor
  · intro h
    obtain ⟨U,hu,hx,_,anti,b,tr,tr2,_⟩ := data x unit
    rw [h] at tr2
    exact ⟨U,hu,support hx anti b tr (tr2.trans (by norm_num))⟩
  rintro ⟨U,hu,h⟩
  let a := Cut16.move U x
  let y := load a
  change ∀ s, s ≠ blade → y s = 0 at h
  have n : ‖y‖^2 = 1 := (load_norm a).trans ((Cut16.norm_preserved U hu x).trans unit)
  have m := blade_occupations y n h
  have lo := diag_lower a
  change (∑ i, occ y i ^ 2) ≤ 16*P₁ (Cut16.move U x) at lo
  rw [m,(Cut16.unchanged U hu x).1] at lo
  exact le_antisymm (upper x unit) (by linarith only [lo])

theorem two_body (x : Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (h : SlaterOrbit x) : P₂ x = 1/6 := by
  have p := (orbit_iff x unit).mpr h
  have pure (z : ℝ) (hz : 0 ≤ z) (w : z = 2-32*P₁ x+36*P₂ x) : P₂ x = 1/6 := by
    linarith only [hz,w,p,affine x unit]
  have nn (f : Form) : 0 ≤ wt f := by
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  obtain ⟨U,_,_,_,_,_,_,_,w,_⟩ := data x unit
  exact pure _ (nn (coeff (load (Cut16.move U x)))) w

#print axioms orbit_iff
#print axioms two_body
end Slater
