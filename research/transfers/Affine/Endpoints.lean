import Affine.Row

/- Compare the derivative of the incident inequality at i after rescaling j
   with the reverse experiment. The same shared coefficient cancels. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 DeletionFock16
set_option maxHeartbeats 3200000

private theorem slope {A B : ℝ} (h : ∀ s : ℝ, 0 ≤ (s^2-1)*(A+(s^2-1)*B)) : A = 0 := by
  let c := |A|+|B|+1
  have hc : 0 < c := by unfold c; positivity
  have hh : 0 < 1+(-A/c) := by
    rw [← mul_pos_iff_of_pos_right hc]
    field_simp
    unfold c
    linarith only [le_abs_self A,abs_nonneg B]
  have z := h (Real.sqrt (1+(-A/c)))
  rw [Real.sq_sqrt hh.le,add_sub_cancel_left] at z
  have ha : 0 < c-B := by unfold c; linarith only [le_abs_self B,abs_nonneg A]
  by_contra hb
  have u := mul_pos (sq_pos_of_ne_zero hb) ha
  field_simp at z
  linarith only [z,u]

theorem derivative (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (i j : Orb) (sat : inc x i = 6*occ x i*(1-occ x i)) :
    6*((1-2*occ x i)*joint x i j + occ x i*occ x j) - shared x i j = 0 := by
  apply slope (B:=6*joint x i j*(occ x j-joint x i j))
  intro s
  have b := incident _ (dil_grade x hx j s) i
  rw [dil_norm,dil_occ,dil_inc,n,sat] at b
  linarith only [b]

theorem stationary (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (sat : ∀ i, inc x i = 6*occ x i*(1-occ x i)) (i j : Orb) :
    (occ x i-occ x j)*joint x i j=0 := by
  have a := derivative x hx n i j (sat i)
  have b := derivative x hx n j i (sat j)
  rw [joint_sym x j i,shared_sym x j i] at b
  linarith only [a,b]

theorem missing {x : Space} {i j : Orb} (e : joint x i j = 0) :
    take j (take i x) = 0 := by
  ext s : 1
  rw [take_at]
  split
  · rfl
  rw [take_at]
  split
  · simp
  let t := insert i (insert j s)
  have h := Finset.single_le_sum (f:=fun a : Finset Orb =>
    if i ∈ a ∧ j ∈ a then ‖x a‖^2 else 0)
    (fun a _ => by dsimp only; split <;> first | exact sq_nonneg _ | exact le_rfl) (Finset.mem_univ t)
  dsimp only at h
  rw [if_pos (by simp [t]),show (∑ a, if i ∈ a ∧ j ∈ a then ‖x a‖^2 else 0) = 0 from e] at h
  have z : x t = 0 := norm_eq_zero.mp (by nlinarith only [h])
  rw [z,mul_zero,mul_zero];rfl

theorem uniform (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (sat : ∀ i, inc x i = 6*occ x i*(1-occ x i)) {i : Orb}
    (hi : 0 < occ x i) (hi' : occ x i < 1) (j : Orb) : occ x i = occ x j := by
  by_contra ne
  have z := (mul_eq_zero.mp (stationary x hx n sat i j)).resolve_left (sub_ne_zero.mpr ne)
  have t : take i (take i x) = 0 := by ext s : 1; simp [take_at]
  have q := two_missing (alt_test x i) (down hx i) (fun h => ne (congrArg (occ x) h))
    t (missing z)
  change _ ≤ 23/16*inc x i*occ x i at q
  have a : 0 < inc x i := by rw [sat]; exact mul_pos (by positivity) (sub_pos.mpr hi')
  have b := congrArg (fun z : ℂ => ‖z‖) (dual_value x i)
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg a.le] at b
  have c := pow_le_pow_left₀ (norm_nonneg _) (pair_bound (make (test x i) (take i x)) (put i x)) 2
  rw [mul_pow] at c
  have p := mul_le_mul_of_nonneg_right q (sq_nonneg ‖put i x‖)
  rw [putnorm,n] at c p
  linarith only [congrArg (fun z : ℝ => z^2) b,c,p,
    congrArg (fun z : ℝ => inc x i*z) (sat i),sq_pos_of_pos a]

theorem endpoints (x : Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (h : 36*P₂ x = 1+20*P₁ x) :
    (P₁ x = 1/4 ∧ P₂ x = 1/6) ∨ (P₁ x = 1/10 ∧ P₂ x = 1/12) := by
  obtain ⟨U,_,hx,n,_,bd,tr,tr2,w,_⟩ := data x unit
  let y := load (Cut16.move U x)
  by_cases f : ∃ i, 0 < occ y i ∧ occ y i < 1
  · obtain ⟨i,hi,hu⟩ := f
    have q := uniform y hx n (saturated hx n tr tr2 w h) hi hu
    have r := Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => (q j).symm
    rw [tr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at r
    norm_num [Orb] at r
    have eq (j : Orb) : occ y j = 2/5 := by rw [← q j];linarith only [r]
    change (∑ i, occ y i ^ 2) = _ at tr2
    simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at tr2
    norm_num [Orb] at tr2
    right;constructor <;> linarith only [tr2,h]
  · have eq (i : Orb) : occ y i ^ 2 = occ y i := by
      rcases (bd i).1.eq_or_lt with a|a
      · rw [← a];norm_num
      have u := le_antisymm (bd i).2 (le_of_not_gt (fun b => f ⟨i,a,b⟩))
      rw [u];norm_num
    have q := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => eq i
    rw [tr2,tr] at q
    left;constructor <;> linarith only [q,h]

theorem strict (x : Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (l : 1/10 < P₁ x) (u : P₁ x < 1/4) : 36*P₂ x < 1+20*P₁ x := by
  apply lt_of_le_of_ne (affine x unit)
  intro h
  rcases endpoints x unit h with a|a <;> linarith only [l,u,a.1]

#print axioms endpoints
#print axioms strict
end CPair
