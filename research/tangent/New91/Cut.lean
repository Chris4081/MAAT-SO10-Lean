import Global.Four
import Affine.Scale
/-! Five-orbital support. Multipliers below are squared weights on Slater
coefficients. The first and last five axes need not be natural orbitals. -/
noncomputable section
namespace New91
open Purity16 Fock16 Finset DeletionFock16
set_option maxHeartbeats 1500000

def top : Fin 5 ↪ Orb := ⟨fun i => ⟨i.val, by omega⟩, by
  intro i j h
  exact Fin.ext (congrArg (fun k : Orb => k.val) h)⟩
def bot : Fin 5 ↪ Orb := ⟨fun i => ⟨i.val+5, by omega⟩, by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
def count (s : Finset Orb) : ℕ := ∑ i, if top i ∈ s then 1 else 0
def S (x : Space) := ∑ i, CPair.occ x (top i)
def scale (x : Space) (p : ℕ → ℝ) : Space :=
  WithLp.toLp 2 fun s => (Real.sqrt (p (count s)) : ℂ)*x s

theorem scale_apply (x : Space) (p : ℕ → ℝ) (s : Finset Orb) :
    scale x p s = (Real.sqrt (p (count s)) : ℂ)*x s := rfl
theorem split (f : Orb → ℝ) : ∑ i, f i = ∑ i, f (top i) + ∑ i, f (bot i) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [← add_assoc]
  rfl

theorem total (s : Finset Orb) : count s + count sᶜ = 5 := by
  have f (i : Fin 5) : (if top i ∈ s then 1 else 0 : ℕ) +
      (if top i ∈ sᶜ then 1 else 0 : ℕ) = 1 := by by_cases h : top i ∈ s <;> simp [h]
  simp only [count,← sum_add_distrib, f]
  simp

theorem erase_top (s : Finset Orb) (i : Fin 5) (h : top i ∈ s) :
    count (s.erase (top i))+1 = count s := by
  have e (j : Fin 5) : (if top j ∈ s.erase (top i) then 1 else 0 : ℕ) +
      (if j=i then 1 else 0 : ℕ) = (if top j ∈ s then 1 else 0) := by
    by_cases q : j=i <;> simp [q,h,top.injective.eq_iff]
  unfold count
  conv_rhs => arg 2; ext j; rw [← e j]
  simp [sum_add_distrib]

theorem erase_bot (s : Finset Orb) (i : Fin 5) :
    count (s.erase (bot i)) = count s := by
  have ne (j : Fin 5) : top j ≠ bot i := by
    intro q
    have := congrArg Fin.val q
    change j.val = i.val+5 at this
    omega
  simp [count,ne]

theorem small (s : Finset Orb) : count s ≤ s.card := by
  have e : count s = (univ.filter fun i => top i ∈ s).card := by
    simp [count]
  rw [e, ← card_map top]
  exact card_le_card (by simp [subset_iff])

theorem scale_coeff (x : Space) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (j k : Orb) (c : ℝ)
    (e : ∀ s : Finset Orb, k ∈ s → j ∈ sᶜ →
      p (count (s.erase k))*p (count (sᶜ.erase j)) = c) :
    CPair.coeff (scale x p) j k = (Real.sqrt c : ℂ) * CPair.coeff x j k := by
  rw [CPair.coeff,CPair.coeff,pair_formula,pair_formula,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases hk : k ∈ s
  · by_cases hj : j ∈ sᶜ
    · simp only [put_at,if_pos hk,if_pos hj,scale_apply,
        ← e s hk hj,Real.sqrt_mul (hp _),Complex.ofReal_mul]
      ring
    simp only [put_at,if_neg hj,mul_zero]
  simp only [put_at,if_neg hk,mul_zero,zero_mul]

def U (k : ℕ) := (4 : ℝ) / 2^k
def T (k : ℕ) : ℝ := if k = 0 then 3/2 else if k = 3 then 2/3 else if k = 4 then 0 else 1

theorem Upos (k : ℕ) : 0 ≤ U k := by unfold U; positivity
theorem Tpos (k : ℕ) : 0 ≤ T k := by unfold T; split_ifs <;> norm_num

def G (x : Space) (i j : Orb) := ‖CPair.coeff x j i‖^2

theorem U_bot (x : Space) (i j : Fin 5) : G (scale x U) (bot i) (bot j) =
    G x (bot i) (bot j)/2 := by
  have e : CPair.coeff (scale x U) (bot j) (bot i) =
      (Real.sqrt (1/2) : ℂ) * CPair.coeff x (bot j) (bot i) := by
    apply scale_coeff x U Upos
    intro s _ _
    rw [erase_bot,erase_bot,U,U,div_mul_div_comm,← pow_add,total]
    norm_num
  rw [G,e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (by norm_num),G]
  ring

theorem U_top (x : Space) (i j : Fin 5) : G (scale x U) (bot i) (top j) =
    G x (bot i) (top j) := by
  have e : CPair.coeff (scale x U) (top j) (bot i) =
      (Real.sqrt 1 : ℂ) * CPair.coeff x (top j) (bot i) := by
    apply scale_coeff x U Upos
    intro s _ hj
    have t : count s + count (sᶜ.erase (top j)) = 4 := by
      have := erase_top _ j hj
      have := total s
      omega
    rw [erase_bot,U,U,div_mul_div_comm,← pow_add,t]
    norm_num
  simp [G,e]

theorem T_top (x : Space) (i j : Fin 5) : G (scale x T) (top i) (top j) =
    G x (top i) (top j) := by
  have e : CPair.coeff (scale x T) (top j) (top i) =
      (Real.sqrt 1 : ℂ) * CPair.coeff x (top j) (top i) := by
    apply scale_coeff x T Tpos
    intro s hi hj
    have t : count (s.erase (top i)) + count (sᶜ.erase (top j)) = 3 := by
      have := erase_top _ i hi
      have := erase_top _ j hj
      have := total s
      omega
    generalize count (s.erase (top i)) = a at *
    generalize count (sᶜ.erase (top j)) = b at *
    have : a ≤ 3 := by omega
    interval_cases a <;> have : b = 3 - _ := Nat.eq_sub_of_add_eq' t <;>
      rw [this] <;> norm_num [T]
  simp [G,e]

theorem energy (x : Space) :
    10*CPair.wt (CPair.coeff x) ≤
    2*(∑ i, ‖create (axis (bot i)) (scale x U)‖^2)^2 +
      (∑ i, ‖create (axis (top i)) (scale x T)‖^2)^2 := by
  have rows (z : Space) (j : Orb) :
      ‖sq z (axis j)‖^2 = (∑ i, G z j (top i)) + (∑ i, G z j (bot i)) := by
    rw [← split (G z j),EuclideanSpace.norm_sq_eq]
    simp only [G,CPair.coeff,sq_apply,create_axis]
  have symm (i j : Orb) : G x i j = G x j i := by
    unfold G CPair.coeff
    rw [pair_neg10,norm_neg]
  have e : 2*CPair.wt (CPair.coeff x) =
      (∑ i, ∑ j, G x (top i) (top j)) + 2*(∑ i, ∑ j, G x (bot i) (top j)) +
      (∑ i, ∑ j, G x (bot i) (bot j)) := by
    have f (i j : Orb) : ‖CPair.coeff x i j‖^2 = G x i j := symm j i
    rw [CPair.wt,mul_div_cancel₀ _ (by norm_num),split]
    simp only [f,split,sum_add_distrib]
    have w : (∑ i, ∑ j, G x (top i) (bot j)) = ∑ i, ∑ j, G x (bot i) (top j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm _ _
    rw [w]
    ring
  have u := AxisBalance.deletion_all (scale x U) bot
  have t := AxisBalance.deletion_all (scale x T) top
  simp only [rows,U_bot,U_top,T_top,sum_add_distrib,← sum_div,Nat.cast_ofNat] at u t
  have z : 0 ≤ ∑ i, ∑ j, G (scale x T) (top i) (bot j) := by unfold G; positivity
  linarith only [u,t,e,z]

end New91
