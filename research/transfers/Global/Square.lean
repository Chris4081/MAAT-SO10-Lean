import Global.Yang

/-! Exterior-square covariance for complex skew coefficients, with the
    ordered-tensor normalization used by Cut16. -/
noncomputable section
namespace YangOrbit
open Finset Fock16 Purity16 DeletionFock16 CPair Paper16
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 2600000

theorem word_eval (a : Four) (x : Space) :
    ⟪word a,x⟫_ℂ = orient a * x (supp a) := by
  by_cases h : Function.Injective a
  · have re : conj (orient a) = orient a := by
      have q := (word_formula a h).2
      rw [← _root_.sq, sq_eq_one_iff] at q
      rcases q with q|q <;> simp [q]
    rw [(word_formula a h).1]
    simp [PiLp.inner_apply,mono,EuclideanSpace.single_apply,RCLike.inner_apply,re,apply_ite (conj : ℂ → ℂ),mul_ite,mul_comm]
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,e,ne⟩ := h
  have p := word_swap a i j ne
  have q : a ∘ Equiv.swap i j = a := by
    funext k
    by_cases ki : k = i
    · simp [ki,e]
    by_cases kj : k = j
    · simp [kj,e]
    simp [Equiv.swap_apply_of_ne_of_ne ki kj]
  rw [q] at p
  have z : word a = 0 := by
    have q : (2:ℂ) • word a = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg];exact p
    exact (smul_eq_zero.mp q).resolve_left (by norm_num)
  rw [orient,z,inner_zero_left]
  simp

theorem empty_take (i : Orb) : take i vac = 0 := by
  ext s : 1
  simp [take_at,vac,mono_at]

theorem square_eval (w : Form) (hw : Alt w) (i j k l : Orb) :
    take l (take k (take j (take i (make w (make w vac))))) =
      (2*(w i j * w k l - w i k * w j l + w i l * w j k)) • vac := by
  have e (i : Orb) : take i (make w vac) = up w i vac := by
    rw [comm hw,empty_take]
    simp [make]
  have lin (c : ℂ) : make w (c • vac) = c • make w vac := by
    unfold make
    simp only [map_smul,← Finset.smul_sum]
    module
  have q (i j : Orb) : take i (up w j vac) = w j i • vac := by
    rw [tl,empty_take];simp [up]
  rw [comm hw,e,map_add,comm hw,q,lin,tl,e]
  simp only [map_add,map_sub,map_smul,e,q,tl]
  module

def quad (w : Form) (x : Four) :=
  w (x 0) (x 1) * w (x 2) (x 3) - w (x 0) (x 2) * w (x 1) (x 3) +
    w (x 0) (x 3) * w (x 1) (x 2)

theorem tensor_square (w : Form) (hw : Alt w) (z : ℂ) (a : Four) :
    tensor (z • make w (make w vac)) a = (2*z / (Real.sqrt 24 : ℂ)) * quad w a := by
  rw [tensor,← word_eval,inner_smul_right,word,adj,adj,adj,adj,square_eval w hw,
    inner_smul_right]
  have v : ⟪vac,vac⟫_ℂ = 1 := by simp [vac,mono,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply,apply_ite (conj : ℂ → ℂ),mul_ite]
  rw [v]
  unfold quad
  ring

def enumerate : Orb × Orb × Orb × Orb ≃ Four where
  toFun := fun p => ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun := fun x => (x 0,x 1,x 2,x 3)
  left_inv := fun _ => rfl
  right_inv := by intro x;funext i;fin_cases i <;> rfl

def seed (w : Form) (x : Four) := w (x 0) (x 1) * w (x 2) (x 3)

def turn (U : Orbit16.Matrix10) (w : Form) : Form := fun i j =>
  ∑ a, ∑ b, U i a * U j b * w a b

theorem seed_act (U : Orbit16.Matrix10) (w : Form) (x : Four) :
    Unitary16.act U (seed w) x = seed (turn U w) x := by
  rw [Unitary16.act,← enumerate.sum_comp]
  simp only [Fintype.sum_prod_type, seed, turn, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show (univ : Finset I) = {0,1,2,3} by decide]
  simp [enumerate,Finset.prod_insert]
  ring

theorem quad_act (U : Orbit16.Matrix10) (w : Form) (x : Four) :
    Unitary16.act U (quad w) x = quad (turn U w) x := by
  let p : Equiv.Perm I := Equiv.swap 1 2
  let q : Equiv.Perm I := Equiv.swap 1 3 * Equiv.swap 2 3
  have split (a : Form) (y : Four) : quad a y =
      seed a y - seed a (y ∘ p) + seed a (y ∘ q) := by
    unfold quad seed
    simp only [Function.comp_apply, show p 0 = 0 by decide +revert,
      show p 1 = 2 by decide +revert, show p 2 = 1 by decide +revert,
      show p 3 = 3 by decide +revert, show q 0 = 0 by decide +revert,
      show q 1 = 3 by decide +revert, show q 2 = 1 by decide +revert,
      show q 3 = 2 by decide +revert]
  rw [split (turn U w),← seed_act,← seed_act,← seed_act,
    Orbit16.slots U (seed w) x p, Orbit16.slots U (seed w) x q]
  simp only [Unitary16.act,split,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]


theorem covariant (U : Orbit16.Matrix10) (w : Form) (hw : Alt w) (z : ℂ)
    (ht : Alt (turn U w)) :
    Unitary16.act U (tensor (z • make w (make w vac))) =
      tensor (z • make (turn U w) (make (turn U w) vac)) := by
  funext x
  rw [tensor_square _ ht, ← quad_act]
  simp only [Unitary16.act,tensor_square w hw,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem make_grade {n : ℕ} (w : Form) {x : Space} (h : grade n x) :
    grade (n+2) (make w x) := by
  have up1 {m : ℕ} {u : Space} (hu : grade m u) (i : Orb) : grade (m+1) (put i u) := by
    intro s ne
    rw [put_at]
    split
    · rename_i h
      rw [hu _ (by have := card_pos.mpr ⟨i,h⟩; rw [card_erase_of_mem h];omega),mul_zero]
    · rfl
  intro s ne
  have temp (i j : Orb) := up1 (up1 h j) i s ne
  simp only [make,ups,map_sum,map_smul,PiLp.smul_apply,eval_sum,temp,smul_zero,
    Finset.sum_const_zero]

theorem square_grade (w : Form) (z : ℂ) : grade 4 (z • make w (make w vac)) := by
  have h : grade 0 vac := by
    intro s ne
    simp [vac,mono_at,show s ≠ ∅ from fun e => ne (by rw [e];rfl)]
  have g : grade 4 (make w (make w vac)) := make_grade w (make_grade w h)
  intro s ne
  rw [PiLp.smul_apply,g s ne,smul_zero]

theorem tensor_inj {x y : Space} (hx : grade 4 x) (hy : grade 4 y) (e : tensor x = tensor y) :
    x = y := by
  have q : load (read x) = load (read y) := by
    have d := congrArg Purity16.compress e
    rw [← load_read x hx, ← load_read y hy,
      Purity16.compress_tensor, Purity16.compress_tensor] at d
    rw [d]
  rwa [load_read x hx,load_read y hy] at q

#print axioms covariant
end YangOrbit
