import Global.Yang
import Global.OffDiag
import Global.Natural
import Hessian.PairMatrices
import Hessian.Intrinsic

/- Ten paired four-blades, written in the numbering of PairBox.degree. -/
noncomputable section
namespace PairLift
open Fock16 Purity16 Finset PairBox Paper16
open scoped InnerProductSpace
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def blade : Fin 10 → Finset Orb :=
  ![{0,1,2,3}, {0,1,4,5}, {0,1,6,7}, {0,1,8,9},
    {2,3,4,5}, {2,3,6,7}, {2,3,8,9}, {4,5,6,7}, {4,5,8,9}, {6,7,8,9}]
def block : Orb → Fin 5 := ![0,0,1,1,2,2,3,3,4,4]
def state (x : PairAmp) : Space :=
  WithLp.toLp 2 fun s => ∑ i, if blade i = s then (x i : ℂ) else 0
def lift (x : PairAmp) : Input := Purity16.read (state x)

theorem inj : Function.Injective blade := by
  have t : ∀ i j, blade i = blade j → i = j := by decide +kernel
  exact fun _ _ h => t _ _ h

theorem at_blade (x : PairAmp) (i : Fin 10) : state x (blade i) = x i := by
  change (∑ j, if blade j = blade i then (x j : ℂ) else 0) = _
  simp [inj.eq_iff]

theorem outside (x : PairAmp) (s : Finset Orb) (hs : ∀ i, blade i ≠ s) :
    state x s = 0 := by
  change (∑ j, if blade j = s then (x j : ℂ) else 0) = _
  simp [hs]

theorem graded (x : PairAmp) : grade 4 (state x) := by
  have c : ∀ i, (blade i).card = 4 := by decide +kernel
  exact fun s h => outside x s fun i e => h (e ▸ c i)

theorem loaded (x : PairAmp) : load (lift x) = state x := load_read _ (graded x)

theorem sum_on {K : Type} [AddCommMonoid K] (x : PairAmp) (f : Finset Orb → K)
    (h : ∀ s, state x s = 0 → f s = 0) : ∑ s, f s = ∑ i, f (blade i) := by
  rw [← sum_subset (subset_univ (univ.image blade)) (by
    intro s _ hs
    exact h s (outside x s fun i e => hs (mem_image.mpr ⟨i,mem_univ _,e⟩))),
    sum_image inj.injOn]

theorem norm_sq (x : PairAmp) : ∑ i, ‖lift x i‖^2 = ∑ i, x i ^2 := by
  rw [← load_norm, loaded, EuclideanSpace.norm_sq_eq, sum_on x _ (by
    intro s hs
    simp [hs])]
  simp [at_blade, Complex.norm_real,Real.norm_eq_abs]

theorem occupation (x : PairAmp) (i : Orb) : CPair.occ (state x) i = degree x (block i) := by
  rw [CPair.occ_sum, sum_on x _ (by
    intro s hs
    simp [hs])]
  simp only [at_blade,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let f : Fin 5 → Finset (Fin 10) := ![{0,1,2,3},{0,4,5,6},{1,4,7,8},{2,5,7,9},{3,6,8,9}]
  have slots : ∀ a : Orb, (univ.filter fun k => a ∈ blade k) = f (block a) := by
    unfold f
    decide +kernel
  rw [← sum_filter,slots]
  generalize block i = a
  fin_cases a <;> simp (config := {decide := true}) [f,degree,Finset.sum_insert] <;> ring

theorem isolated : ∀ k l, ∀ i ∈ blade k, ∀ j ∈ blade l,
    (blade k).erase i = (blade l).erase j → i = j := by decide +kernel

theorem off (x : PairAmp) (i j : Orb) (hne : i ≠ j) :
    ⟪take j (state x),take i (state x)⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun s _ => ?_
  rw [take_at,take_at]
  by_cases a : i ∈ s
  · simp [a]
  by_cases b : j ∈ s
  · simp [b]
  by_cases u : ∀ k, blade k ≠ insert i s
  · simp [outside x _ u]
  by_cases v : ∀ l, blade l ≠ insert j s
  · simp [outside x _ v]
  push Not at u v
  obtain ⟨k,hk⟩ := u
  obtain ⟨l,hl⟩ := v
  exact (hne (isolated k l i (by simp [hk]) j (by simp [hl])
    (by rw [hk,hl,erase_insert a,erase_insert b]))).elim

theorem entry (x : PairAmp) (i j : Orb) :
    4 * gamma (tensor (load (lift x))) 1 (fun _ => i) (fun _ => j) =
      if i = j then (degree x (block i) : ℂ) else 0 := by
  rw [loaded,CPair.contraction_entry _ (graded x)]
  split
  next h =>
    subst j
    rw [inner_self_eq_norm_sq_to_K,← occupation,CPair.occ]
    simp
  next h => exact off x i j h

end PairLift
#print axioms PairLift.norm_sq
#print axioms PairLift.entry
