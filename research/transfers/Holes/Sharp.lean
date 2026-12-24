import Holes.Design
/-! Exact curved maximum in nine orbitals, including both endpoints. -/
noncomputable section
namespace ParticleHole.Design
open Fock16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4500000

theorem hodge0 :
    sg 8 (row 0) * phase (insert 8 (row 0)) = 1 ∧
    sg 8 (row 1) * phase (insert 8 (row 1)) = 1 := by
  have full : (Finset.univ : Site) = {0,1,2,3,4,5,6,7,8} := by decide
  have a : row 0 = {0,2,4,6} := by decide
  have b : row 1 = {1,3,5,7} := by decide
  rw [a,b]
  simp only [phase,sg,full]
  simp (config := {decide := true})

theorem projected8 (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    direction (wave t) 8 = ((1-t:ℝ):ℂ) := by
  rw [direction_apply,expansion]
  let f (i : Label) := (amp t i:ℂ) * take 8 (dual (wave t)) (row i)
  have cut : ∑ i, f i = ∑ i ∈ ({0,1} : Finset Label), f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ ne
    have q : 2 ≤ i := by
      rw [Finset.mem_insert,Finset.mem_singleton] at ne
      exact (by decide : ∀ i : Label, ¬ (i=0 ∨ i=1) → 2 ≤ i) i ne
    unfold f
    rw [take_at,if_pos (cyclic i q),mul_zero]
  change ∑ i, f i = _
  rw [cut,Finset.sum_pair (by decide : (0:Label)≠1)]
  have a : (insert (8:Axis) (row 0))ᶜ = row 1 := by decide
  have b : (insert (8:Axis) (row 1))ᶜ = row 0 := by decide
  have e : amp t 1 = amp t 0 := by simp [amp]
  unfold f
  rw [take_at,if_neg (by decide : (8:Axis) ∉ row 0),dual_at,← mul_assoc (sg 8 (row 0)),hodge0.1,
    one_mul,a,wave_at,Complex.conj_ofReal,
    take_at,if_neg (by decide : (8:Axis) ∉ row 1),dual_at,← mul_assoc (sg 8 (row 1)),hodge0.2,
    one_mul,b,wave_at,Complex.conj_ofReal,e,←pow_two,←Complex.ofReal_pow,
    amplitude t lo hi,if_pos (by decide : (0:Label)<2)]
  push_cast
  ring

theorem lower (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-t)^2 ≤ W (wave t) := by
  rw [W,EuclideanSpace.norm_sq_eq]
  have e : ‖direction (wave t) 8‖^2 = (1-t)^2 := by
    rw [projected8 t lo hi,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← e]
  exact Finset.single_le_sum (f:=fun i => ‖direction (wave t) i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

def branch (p : ℝ) : ℝ := (32*p-2+(5+Real.sqrt (1152*p-128))^2/81)/36

theorem bound (x : H Axis) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (p : ℝ) (hp : purity1 4 x = p) : purity2 4 x ≤ branch p := by
  have s : S x = 16*p := by
    norm_num [purity1] at hp
    linarith only [hp]
  have w := curve x hx hu rfl
  rw [s,show 72*(16*p)-128=1152*p-128 by ring] at w
  have c := compatible9 x hx hu rfl
  rw [Compatible,if_neg (by decide : Fintype.card Axis ≠ 8)] at c
  rw [formula,c,delta,s]
  norm_num [branch,count2]
  linarith only [w]

theorem attains (p : ℝ) (lo : 1/9 ≤ p) (hi : p ≤ 1/8) :
    ∃ x : H Axis, grade 4 x ∧ ‖x‖^2=1 ∧ purity1 4 x = p ∧ purity2 4 x = branch p := by
  let r := Real.sqrt (1152*p-128)
  let t := (4-r)/9
  have rr : r^2 = 1152*p-128 := Real.sq_sqrt (by linarith only [lo])
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have rm : r ≤ 4 := by nlinarith only [rr,hi]
  have l : 0 ≤ t := div_nonneg (by linarith only [rm]) (by norm_num)
  have h : t ≤ 1 := by unfold t; linarith only [rn]
  have s : S (wave t) = 16*p := by
    rw [spectrum _ l h]
    unfold t
    linarith only [rr]
  have hp : purity1 4 (wave t) = p := by
    rw [purity1,s]
    push_cast
    ring
  refine ⟨wave t,sector _,unit t l h,hp,le_antisymm (bound _ (sector _) (unit t l h) _ hp) ?_⟩
  have c := compatible9 _ (sector t) (unit t l h) rfl
  rw [Compatible,if_neg (by decide : Fintype.card Axis ≠ 8)] at c
  rw [formula,c,delta,s]
  have w := lower t l h
  norm_num [branch,count2]
  unfold t r at w
  linarith only [w]

theorem sharp (p : ℝ) (lo : 1/9 ≤ p) (hi : p ≤ 1/8) :
    IsGreatest {q : ℝ | ∃ x : H Axis, grade 4 x ∧ ‖x‖^2=1 ∧ purity1 4 x=p ∧ purity2 4 x=q}
      (branch p) := by
  refine ⟨attains p lo hi,?_⟩
  rintro _ ⟨x,hx,hu,hp,rfl⟩
  exact bound _ hx hu p hp

#print axioms sharp
end ParticleHole.Design
