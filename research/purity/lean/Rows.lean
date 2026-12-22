import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace VPositive
set_option maxHeartbeats 4200000

-- Fields are the four actual rows in a common inner frame.
structure Rows (E : Type*) where
  a : E
  b : E
  c : E
  d : E

variable {E J G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup J] [NormedAddCommGroup G]
def left (F : Rows E) : ℝ := ‖F.a‖^2+‖F.b‖^2
def right (F : Rows E) : ℝ := ‖F.c‖^2+‖F.d‖^2
def mass (F : Rows E) : ℝ := left F + right F
def wedgeNorm (W : J → E → G) (a b : J) (c d : E) := ‖W a d-W b c‖^2
-- Sum of the six orthogonal internal outputs (12,34,13,14,23,24).
def product (W : J → E → G) (j : Rows J) (F : Rows E) :=
  wedgeNorm W j.a j.b F.a F.b + wedgeNorm W j.c j.d F.c F.d +
  wedgeNorm W j.a j.c F.a F.c + wedgeNorm W j.a j.d F.a F.d +
  wedgeNorm W j.b j.c F.b F.c + wedgeNorm W j.b j.d F.b F.d

def paired (Q : E → E → ℂ) (F : Rows E) : Prop :=
  Q F.a F.c = 0 ∧ Q F.a F.d = 0 ∧ Q F.b F.c = 0 ∧ Q F.b F.d = 0

def sqWedge (Q : E → E → ℂ) (F : Rows E) :=
  4*(‖Q F.a F.b‖^2 + ‖Q F.c F.d‖^2 + ‖Q F.a F.c‖^2 +
    ‖Q F.a F.d‖^2 + ‖Q F.b F.c‖^2 + ‖Q F.b F.d‖^2)

theorem one (W : J → E → G) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (a b : J) (c d : E) :
    wedgeNorm W a b c d ≤ (‖a‖*‖d‖+‖b‖*‖c‖)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (cap a d) (cap b c))) 2

def dotL (j : Rows J) (F : Rows E) := ‖j.a‖*‖F.a‖+‖j.b‖*‖F.b‖
def dotR (j : Rows J) (F : Rows E) := ‖j.c‖*‖F.c‖+‖j.d‖*‖F.d‖

theorem four (W : J → E → G) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (j : Rows J) (F : Rows E) (unit : mass j = 1) :
    product W j F ≤ mass F + 2 * dotL j F * dotR j F := by
  have t := congrArg (fun x => x * mass F) unit
  unfold product
  have u := one W cap j.a j.b F.a F.b
  have v := one W cap j.c j.d F.c F.d
  have h := sq_nonneg (‖j.a‖*‖F.a‖-‖j.b‖*‖F.b‖)
  have k := sq_nonneg (‖j.c‖*‖F.c‖-‖j.d‖*‖F.d‖)
  unfold mass left right at t ⊢
  unfold dotL dotR
  linarith only [t,u,v,h,k,one W cap j.a j.c F.a F.c,one W cap j.a j.d F.a F.d,
    one W cap j.b j.c F.b F.c,one W cap j.b j.d F.b F.d]

theorem two_pairs (Q : E → E → ℂ) (cap : ∀ a b, ‖Q a b‖ ≤ ‖a‖*‖b‖)
    (F : Rows E) (frame : paired Q F) :
    sqWedge Q F + 2*left F*right F ≤ (mass F)^2 := by
  obtain ⟨ac,ad,bc,bd⟩ := frame
  unfold sqWedge mass left right
  rw [ac,ad,bc,bd,norm_zero]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (cap F.a F.b) 2,
    pow_le_pow_left₀ (norm_nonneg _) (cap F.c F.d) 2,
    sq_nonneg (‖F.a‖^2-‖F.b‖^2),sq_nonneg (‖F.c‖^2-‖F.d‖^2)]

theorem joint_rows (W : J → E → G) (Q : E → E → ℂ)
    (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖) (top : ∀ a b, ‖Q a b‖ ≤ ‖a‖*‖b‖)
    (j : Rows J) (F : Rows E) (unit : mass j = 1) (frame : paired Q F) :
    ∃ r : ℝ, 0 ≤ r ∧ 2*r ≤ mass F ∧ 2*r^2+sqWedge Q F ≤ (mass F)^2 ∧
      product W j F ≤ mass F+r := by
  let r := 2*dotL j F*dotR j F
  have l : (dotL j F)^2 ≤ left j * left F := by
    unfold dotL left
    linarith only [sq_nonneg (‖j.a‖*‖F.b‖-‖j.b‖*‖F.a‖)]
  have w : (dotR j F)^2 ≤ right j * right F := by
    unfold dotR right
    linarith only [sq_nonneg (‖j.c‖*‖F.d‖-‖j.d‖*‖F.c‖)]
  have f1 : 0 ≤ left F := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have f2 : 0 ≤ right F := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have j1 : 0 ≤ left j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hj : 4*left j*right j ≤ 1 := by
    unfold mass at unit
    linarith only [congrArg (fun x : ℝ => x^2) unit,sq_nonneg (left j-right j)]
  have rr : r^2 ≤ left F*right F := by
    unfold r
    linarith only [mul_le_mul l w (sq_nonneg _) (mul_nonneg j1 f1),
      mul_le_mul_of_nonneg_right hj (mul_nonneg f1 f2)]
  refine ⟨r,?_,?_,by linarith only [rr,two_pairs Q top F frame],four W cap j F unit⟩
  · unfold r dotL dotR
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  · unfold mass
    by_contra! h
    linarith only [rr,sq_nonneg (left F-right F),
      mul_pos (sub_pos.mpr h) (show 0 < 2*r+(left F+right F) by linarith only [f1,f2,h])]
#print axioms one
#print axioms four
#print axioms two_pairs
#print axioms joint_rows
end VPositive
