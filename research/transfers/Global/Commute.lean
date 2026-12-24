import Global.Reflect
/-! An orbital reflection orthogonal to the selected axis commutes with
    its dilation and preserves the occupation of that axis. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

def dilMap (i : Orb) (r : ℝ) : Space →ₗ[ℂ] Space where
  toFun x := dil x i r
  map_add' x y := by
    ext s : 1
    by_cases h : i ∈ s <;> simp [dil,h,mul_add]
  map_smul' c x := by
    ext s : 1
    by_cases h : i ∈ s <;> simp [dil,h]
    ring

theorem move_take (x : Space) (i j : Orb) (r : ℝ) (ne : i ≠ j) :
    take j (dil x i r) = dil (take j x) i r := by
  ext s : 1
  by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [take_at,dil,ne,a,b]
  ring

theorem dil_flip (x : Space) (i : Orb) (r : ℝ) (u : V Orb) (e : u i = 0) :
    dil (flipU u x) i r = flipU u (dil x i r) := by
  have p (y : Space) : dilMap i r (create u y) = create u (dilMap i r y) := by
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i=j
    · subst j;rw [e,zero_smul,zero_smul]
    · rw [show dilMap i r (put j y) = put j (dilMap i r y) from (move_put y i j r h).symm]
  have q : dilMap i r (lower u x) = lower u (dilMap i r x) := by
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i=j
    · subst j;rw [e,map_zero,zero_smul,zero_smul]
    · rw [show dilMap i r (take j x) = take j (dilMap i r x) from (move_take x i j r h).symm]
  change dilMap i r (flipU u x) = flipU u (dilMap i r x)
  rw [flipU,map_sub,map_smul,p,q,flipU]

theorem keep_occ (x : Space) (i : Orb) (u : V Orb) (hu : ‖u‖=1) (e : u i = 0) :
    occ (flipU u x) i = occ x i := by
  have p := putnorm (flipU u x) i
  rw [flip_put _ hu,e,map_zero,mul_zero,zero_smul,sub_zero,
    flip_norm _ hu,flip_norm _ hu,putnorm] at p
  linarith only [p]

#print axioms dil_flip
#print axioms keep_occ
end CPair
