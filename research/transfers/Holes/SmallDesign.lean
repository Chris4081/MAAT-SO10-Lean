import Holes.Frontier
/-! An interpolation lemma for the one-body purity domain. -/
noncomputable section
namespace ParticleHole.Low
open Fock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {n d m r : ℕ}

def hits (R : Fin m → Finset (Fin d)) (i : Fin d) :=
  (univ.filter fun k => i ∈ R k).card

structure Balanced (n r : ℕ) (R : Fin m → Finset (Fin d)) : Prop where
  size : ∀ i, (R i).card = n
  spread : ∀ i j, i ≠ j → (R i \ R j).card ≥ 2
  frequency : ∀ i, hits R i = 0 ∨ hits R i * r = n * m

variable (R : Fin m → Finset (Fin d)) (j : Fin m)
def prob (t : ℝ) (i : Fin m) := (if j=i then 1-t else 0) + t/m
def state (t : ℝ) : H (Fin d) := ∑ i, EuclideanSpace.single (R i) (↑(Real.sqrt (prob j t i)):ℂ)
def occ (t : ℝ) (i : Fin d) :=
  (if i ∈ R j then 1-t else 0) + (hits R i:ℝ)*(t/m)

variable (h : Balanced n r R)
include h
theorem no_dups (a b : Fin m) (e : R a = R b) : a=b := by
  by_contra ne
  have t := h.spread a b ne
  simp [e] at t

theorem state_at (t : ℝ) (i : Fin m) :
    state R j t (R i) = (Real.sqrt (prob j t i):ℂ) := by
  rw [state,eval_sum,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro u _ ne
  have e : R i ≠ R u := fun eq => ne (no_dups _ h i u eq).symm
  simp [EuclideanSpace.single_apply,e]

omit h in
theorem absent (t : ℝ) (s : Finset (Fin d)) (e : ∀ i, s ≠ R i) :
    state R j t s = 0 := by
  rw [state,eval_sum]
  exact sum_eq_zero fun i _ => by simp [EuclideanSpace.single_apply,e i]

theorem sector (t : ℝ) : grade n (state R j t) := by
  intro s ne
  exact absent _ _ _ _ fun i e => ne (e ▸ h.size i)

omit h in
theorem expansion (t : ℝ) (v : H (Fin d)) :
    ⟪state R j t,v⟫_ℂ = ∑ i, (Real.sqrt (prob j t i):ℂ)*v (R i) := by
  rw [state,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply,sum_eq_single_of_mem (R i) (mem_univ _)]
  · simp [RCLike.inner_apply,mul_comm]
  intro s _ ne
  simp [EuclideanSpace.single_apply,ne]

omit h in
theorem amp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin m) :
    (Real.sqrt (prob j t i))^2 = prob j t i := by
  apply Real.sq_sqrt
  rcases ht with ⟨l,u⟩
  unfold prob
  split
  · exact add_nonneg (sub_nonneg.mpr u) (by positivity)
  · positivity

theorem unit (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖state R j t‖^2 = 1 := by
  have e := expansion R j t (state R j t)
  simp only [state_at _ _ h,← pow_two,←Complex.ofReal_pow,amp _ _ ht,
    ←Complex.ofReal_sum] at e
  rw [inner_self_eq_norm_sq_to_K] at e
  change (↑‖state R j t‖:ℂ)^2 = _ at e
  rw [← Complex.ofReal_pow] at e
  rw [Complex.ofReal_injective e]
  have z : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 from (Nat.zero_lt_of_lt j.isLt).ne')
  simp [prob,sum_add_distrib,mul_div_cancel₀ _ z]

theorem off (t : ℝ) (i k : Fin d) (ne : i ≠ k) : one (state R j t) i k = 0 := by
  rw [one,take_adj,expansion]
  refine sum_eq_zero fun u _ => ?_
  rw [put_at,take_at]
  split
  · rename_i hi
    split
    · simp
    · have z : state R j t (insert k ((R u).erase i)) = 0 := by
        refine absent _ _ _ _ fun l hl => ?_
        have ul : u ≠ l := by
          intro eq
          subst l
          have e : i ∈ insert k ((R u).erase i) := by rw [hl];exact hi
          simp [ne] at e
        have sub : R u \ R l ⊆ {i} := by
          rw [← hl]
          intro a g
          simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton] at g ⊢
          tauto
        have s := card_le_card sub
        rw [card_singleton] at s
        exact (by omega : ¬ (R u \ R l).card ≥ 2) (h.spread u l ul)
      rw [z,mul_zero,mul_zero,mul_zero]
  · simp

theorem diagonal (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin d) :
    one (state R j t) i i = ↑(occ R j t i) := by
  rw [one,take_adj,expansion]
  have e (k : Fin m) : (Real.sqrt (prob j t k):ℂ) * put i (take i (state R j t)) (R k) =
      ↑((if j=k then (if i ∈ R k then 1-t else 0) else 0) + (if i ∈ R k then t/m else 0)) := by
    rw [put_take_at]
    by_cases v : i ∈ R k
    · rw [if_pos v,state_at _ _ h,←pow_two,←Complex.ofReal_pow,amp _ _ ht]
      simp [v,prob]
    · simp [v]
  simp only [e,←Complex.ofReal_sum,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem purity (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    S (state R j t) = ∑ i, (occ R j t i)^2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _),diagonal R j h t ht,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  intro k _ u
  rw [off _ _ h _ _ _ (Ne.symm u)]
  simp

include j in
theorem fill (hn : 0 < n) (hr : 0 < r) (p : ℝ) (lo : 1/(r:ℝ) ≤ p) (hi : p ≤ 1/n) :
    (fibre (Fin d) n p).Nonempty := by
  let f (t : ℝ) := ∑ i, (occ R j t i)^2
  have cont : Continuous f := by
    apply continuous_finset_sum
    intro i _
    unfold occ
    split <;> fun_prop
  have a : f 0 = n := by
    have e (i : Fin d) : (occ R j 0 i)^2 = if i ∈ R j then (1:ℝ) else 0 := by
      by_cases v : i ∈ R j <;> simp [occ,v]
    simp only [f,e,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one,h.size]
  have b : f 1 = ((n:ℝ)/r)*n := by
    have z : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 from (Nat.zero_lt_of_lt j.isLt).ne')
    have e (i : Fin d) : (occ R j 1 i)^2 = ((n:ℝ)/r)*occ R j 1 i := by
      simp only [occ,sub_self,ite_self,zero_add]
      rcases h.frequency i with v|v
      · simp [v]
      · have g : (hits R i:ℝ)*r=n*(m:ℝ) := by exact_mod_cast v
        have ge : (hits R i:ℝ)*(1/m)=n/(r:ℝ) := by field_simp; linarith only [g]
        rw [ge,pow_two]
    have o : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have w := trace _ (sector R j h 1) (unit R j h 1 o)
    simp only [diagonal _ _ h _ o,Complex.ofReal_re] at w
    simp only [f,e,← Finset.mul_sum,w]
  have z : (n:ℝ)^2*p ∈ Set.Icc (f 1) (f 0) := by
    rw [a,b]
    constructor
    · rw [show (n:ℝ)/r*n = (n:ℝ)^2*(1/r) by ring]
      exact mul_le_mul_of_nonneg_left lo (sq_nonneg (n:ℝ))
    · have m := mul_le_mul_of_nonneg_left hi (sq_nonneg (n:ℝ))
      have e : (n:ℝ)^2*(1/n)=n := by field_simp
      rwa [e] at m
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cont.continuousOn z
  refine ⟨_,state R j t,sector _ _ h _,unit _ _ h t ht,?_,rfl⟩
  rw [purity1,purity R j h t ht]
  change f t / _ = _
  rw [eq,mul_div_cancel_left₀ _ (by positivity)]

end ParticleHole.Low
