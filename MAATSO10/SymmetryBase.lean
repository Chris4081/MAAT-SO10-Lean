import MAATSO10.Paper
/-! Global point symmetries of the two-field scalar potential. We use explicit
squared Euclidean distances, never the default sup norm on a function type. -/
noncomputable section
namespace MAAT.Heavy
open scoped Matrix

abbrev Fields := Four × Four
def dot (x y : Four) : ℝ := ∑ i, x i * y i
def U (x : Four) : Four := (2 : ℝ)⁻¹ • grad6 x

lemma dot_self (x : Four) : dot x x = N x := by simp only [N_coords,dot,pow_two]
lemma dot_comm (x y : Four) : dot x y = dot y x := by simp only [dot,mul_comm]
lemma dot_sub (x y z : Four) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma dot_add (x y z : Four) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma dot_smul (t : ℝ) (x y : Four) : dot (t • x) y = t * dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma dot_right (t : ℝ) (x y : Four) : dot x (t • y) = t * dot x y := by
  rw [dot_comm,dot_smul,dot_comm]
lemma dot_test {x y : Four} (h : ∀ z, dot x z = dot y z) : x = y := by
  funext i
  simpa [dot,Pi.single_apply] using h (Pi.single i 1)
lemma nn (x : Four) : 0 ≤ N x := by rw [N_coords]; positivity
@[simp] lemma n0 : N 0 = 0 := by simp [N_coords]
lemma n_eq_zero {x : Four} (h : N x = 0) : x = 0 := by
  by_contra hn
  exact (N_pos hn).ne' h
lemma n_sub (x y : Four) : N (x-y) = N x + N y - 2*dot x y := by
  rw [← dot_self,dot_sub, dot_comm x, dot_sub,dot_comm y (x-y),dot_sub,
    dot_self,dot_self,dot_comm y x]; ring
lemma n_sum (x y : Four) : N (x+y) = N x + N y + 2*dot x y := by
  rw [← dot_self,dot_add, dot_comm x, dot_add,dot_comm y (x+y),dot_add,
    dot_self,dot_self,dot_comm y x]; ring

theorem U_derivative (x y : Four) : dot (U x) y = fderiv ℝ C x y / 6 := by
  rw [U,dot_smul,dot,grad6_eq]; ring
theorem U_sq (x : Four) : N (U x) = Z4 x := by rw [U,N_scale,grad_norm]; ring
lemma U_scale (r : ℝ) (x : Four) : U (r • x) = r^2 • U x := by
  apply dot_test; intro y
  rw [dot_smul,U_derivative,U_derivative,cubic_derivative,cubic_derivative,
      op_scale,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]; ring
@[simp] lemma u0 : U 0 = 0 := by simpa using U_scale 0 (0 : Four)
lemma U_euler (x : Four) : dot (U x) x = C x / 2 := by
  rw [U_derivative,cubic_derivative,trace₃]; ring
theorem nontrivial_U : 0 < N (U (XC 1 1)) := by
  apply N_pos; intro h
  have hh := U_euler (XC 1 1)
  rw [h] at hh
  simp [dot] at hh
  exact cayley_nonzero (b := 1) (by norm_num : (0:ℝ) < 1) (by linarith)

def radius (z : Fields) := N z.1 + N z.2
def product (z w : Fields) := dot z.1 w.1 + dot z.2 w.2
def energy (v a b l M g k : ℝ) (z : Fields) :=
  V v a b l z.1 + N (M • z.2 - g • U z.1) / 2 + k * (dot z.1 z.2)^2 / 2
def shifted (v a b l M g k δ : ℝ) (z : Fields) :=
  energy v a b l M g k z + δ * N (U z.1) / 2

def Symmetry (F : Fields → ℝ) (f : Fields → Fields) : Prop :=
  Function.Surjective f ∧ (∀ x y, radius (f x - f y) = radius (x-y)) ∧ ∀ x, F (f x) = F x

lemma prod_sub (z w : Fields) :
    radius (z-w) = radius z + radius w - 2*product z w := by
  simp only [radius,product,Prod.fst_sub,Prod.snd_sub,n_sub]; ring
lemma prod_test {x y : Fields} (h : ∀ z, product x z = product y z) : x=y := by
  apply Prod.ext
  · apply dot_test; intro w; simpa [product,dot] using h (w,0)
  · apply dot_test; intro w; simpa [product,dot] using h (0,w)
lemma zero_radius {x : Fields} (h : radius x = 0) : x = 0 := by
  unfold radius at h
  exact Prod.ext (n_eq_zero (by linarith [nn x.1,nn x.2]))
    (n_eq_zero (by linarith [nn x.1,nn x.2]))
lemma rot (a : Axis) (z : Fields) :
    let w : Fields := (changeAxes (flipMatrix a) z.1, changeAxes (flipMatrix a) z.2)
    radius w = radius z ∧ ∀ v b c l M g k, energy v b c l M g k w = energy v b c l M g k z := by
  have h := flipOrth a
  refine ⟨by simp only [radius,oN _ h],?_⟩
  intro v b c l M g k
  simp only [energy,V,oP _ h,oC _ h,oN _ h,n_sub,N_scale,dot_smul,
    dot_right,U,grad_change _ h]
  simp only [dot,change_dot _ h]

lemma flip_nonpos (F : Fields → ℝ)
    (inv : ∀ (i : Axis) (z : Fields), F (changeAxes (flipMatrix i) z.1,
      changeAxes (flipMatrix i) z.2) = F z) (z p : Fields) :
    ∃ w, F w = F z ∧ radius w = radius z ∧ product w p ≤ 0 := by
  let score (s : Finset Axis) (w : Fields) :=
    ∑ j : Blade, if Disjoint j.val s then w.1 j * p.1 j + w.2 j * p.2 j else 0
  have step (s : Finset Axis) (w : Fields) :
      ∃ u, F u = F w ∧ radius u = radius w ∧ product u p ≤ score s w := by
    induction s using Finset.induction_on generalizing w with
    | empty => exact ⟨w,rfl,rfl,by simp [score,product,dot,Finset.sum_add_distrib]⟩
    | @insert i s _ ih =>
      let y : Fields := (changeAxes (flipMatrix i) w.1,changeAxes (flipMatrix i) w.2)
      have avg : score s w + score s y = 2 * score (insert i s) w := by
        unfold score
        rw [← Finset.sum_add_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [y,flipCoord,Finset.disjoint_insert_right]
        split_ifs <;> first | ring1 | grind
      by_cases h : score s w ≤ score (insert i s) w
      · obtain ⟨u,hu,hr,he⟩ := ih w
        exact ⟨u,hu,hr,he.trans h⟩
      obtain ⟨u,hu,hr,he⟩ := ih y
      exact ⟨u,hu.trans (inv i w),hr.trans (rot i w).1,by linarith⟩
  have hz : score .univ z = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < j.val.card by rw [j.property]; decide)
    exact if_neg (fun h => Finset.disjoint_left.mp h hi (Finset.mem_univ _))
  simpa only [hz] using step .univ z

end MAAT.Heavy
