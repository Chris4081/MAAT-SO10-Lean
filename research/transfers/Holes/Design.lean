import Holes.Nine
/-! The two parity determinants and eight cyclic determinants from the
    addendum, in increasing-index coordinates. All incidence checks reduce
    in the Lean kernel. -/
noncomputable section
namespace ParticleHole.Design
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000
abbrev Axis := Fin 9
abbrev Label := Fin 10
abbrev Site := Finset Axis

def row : Label → Site := ![
  {0,2,4,6}, {1,3,5,7},
  {0,1,3,8}, {1,2,4,8}, {2,3,5,8}, {3,4,6,8},
  {4,5,7,8}, {5,6,0,8}, {6,7,1,8}, {7,0,2,8}]

theorem size : ∀ j, (row j).card = 4 := by decide
theorem nodup : ∀ i j, row i = row j → i=j := by decide
theorem spread : ∀ i j, i ≠ j → (row i \ row j).card ≥ 2 := by decide
theorem cyclic : ∀ i, 2 ≤ i → (8:Axis) ∈ row i := by decide

def count (i : Axis) (b : Bool) :=
  (Finset.univ.filter fun k : Label => decide (k<2)=b ∧ i ∈ row k).card

theorem counts : ∀ i, count i true = (if i=8 then 0 else 1) ∧
    count i false = (if i=8 then 8 else 3) := by decide

def amp (t : ℝ) (i : Label) := if i<2 then Real.sqrt ((1-t)/2) else Real.sqrt (t/8)
def wave (t : ℝ) : H Axis := ∑ i, EuclideanSpace.single (row i) ((amp t i):ℂ)

theorem wave_at (t : ℝ) (j : Label) : wave t (row j) = (amp t j:ℂ) := by
  rw [wave,eval_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  intro i _ ne
  have e : row j ≠ row i := fun h => ne (nodup i j h.symm)
  simp [EuclideanSpace.single_apply,e]

theorem absent (t : ℝ) (s : Site) (h : ∀ i, s ≠ row i) : wave t s = 0 := by
  rw [wave,eval_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [EuclideanSpace.single_apply,h i]

theorem sector (t : ℝ) : grade 4 (wave t) := by
  intro s ne
  exact absent _ _ fun i e => ne (e ▸ size i)

theorem expansion (t : ℝ) (v : H Axis) :
    ⟪wave t,v⟫_ℂ = ∑ i, (amp t i:ℂ) * v (row i) := by
  rw [wave,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply,Finset.sum_eq_single_of_mem (row i) (Finset.mem_univ _)]
  · simp [RCLike.inner_apply,mul_comm]
  intro s _ ne
  simp [EuclideanSpace.single_apply,ne]

theorem amplitude (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (i : Label) :
    (amp t i)^2 = if i<2 then (1-t)/2 else t/8 := by
  unfold amp
  split
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by positivity)]

theorem unit (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : ‖wave t‖^2 = 1 := by
  have e := expansion t (wave t)
  simp only [wave_at,← pow_two,←Complex.ofReal_pow,amplitude _ lo hi,
    ←Complex.ofReal_sum] at e
  rw [inner_self_eq_norm_sq_to_K] at e
  change (↑‖wave t‖:ℂ)^2 = _ at e
  rw [← Complex.ofReal_pow] at e
  rw [Complex.ofReal_injective e]
  norm_num [Fin.sum_univ_succ,Fin.lt_def]
  ring

theorem moved (t : ℝ) (i k : Axis) (ne : i ≠ k) (j : Label)
    (hi : i ∈ row j) (hk : k ∉ (row j).erase i) :
    wave t (insert k ((row j).erase i)) = 0 := by
  refine absent _ _ fun l hl => ?_
  have jl : j ≠ l := by
    intro eq
    subst l
    have e : i ∈ insert k ((row j).erase i) := by rw [hl];exact hi
    simp [ne] at e
  have sub : row j \ row l ⊆ {i} := by
    rw [← hl]
    intro a h
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton] at *
    tauto
  have s := Finset.card_le_card sub
  rw [Finset.card_singleton] at s
  exact (by omega : ¬ (row j \ row l).card ≥ 2) (spread j l jl)

theorem off (t : ℝ) (i k : Axis) (ne : i ≠ k) : one (wave t) i k = 0 := by
  rw [one,take_adj,expansion]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [put_at,take_at]
  split
  · rename_i h
    split
    · simp
    · rename_i h'
      simp only [moved t i k ne j h h',mul_zero]
  · simp

theorem occupation (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (i : Axis) :
    one (wave t) i i = ↑(if i=8 then t else (4-t)/8) := by
  rw [one,take_adj,expansion]
  have e (k : Label) : (amp t k:ℂ) * put i (take i (wave t)) (row k) =
      (if decide (k<2)=true ∧ i ∈ row k then (((1-t)/2:ℝ):ℂ) else 0) +
      (if decide (k<2)=false ∧ i ∈ row k then ((t/8:ℝ):ℂ) else 0) := by
    rw [put_take_at]
    by_cases h : i ∈ row k
    · rw [if_pos h,wave_at,←pow_two,←Complex.ofReal_pow,amplitude _ lo hi]
      by_cases a : k < 2 <;> simp [h,a]
    · simp [h]
  simp only [e,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul]
  change (count i true:ℂ) * _ + (count i false:ℂ) * _ = _
  rw [(counts i).1,(counts i).2]
  split <;> push_cast <;> ring

theorem spectrum (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    S (wave t) = t^2 + (4-t)^2/8 := by
  have h (i : Axis) : ∑ k, ‖one (wave t) i k‖^2 = (if i=8 then t else (4-t)/8)^2 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),occupation t lo hi,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    intro k _ n
    rw [off _ _ _ (Ne.symm n)]
    simp
  simp only [S,h]
  norm_num [Fin.sum_univ_succ,Fin.ext_iff]
  ring

end ParticleHole.Design
