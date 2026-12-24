import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
namespace CF16
open Module
open scoped InnerProductSpace
set_option maxHeartbeats 4500000
abbrev Basis4 (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :=
  OrthonormalBasis (Fin 4) ℂ U
variable {U E G H K : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Mixed (c d e L z η : ℝ) : Prop :=
  ∃ ρ i j f g : ℝ, ρ^2=L*(1-L) ∧
    i^2+j^2 ≤ 1+ρ ∧ 2*i^2+j^2 ≤ 2 ∧
    f^2+g^2=c ∧ η^2 ≤ e*f^2 ∧ z^2 ≤ 4*d*(i*f+j*g)^2

def mass (B : Basis4 U) (J : U →ₗ[ℂ] G) := ∑ i, ‖J (B i)‖^2
def top (B : Basis4 U) (J : U →ₗ[ℂ] G) := ‖J (B 0)‖^2 + ‖J (B 1)‖^2
def sq (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) :=
  (∑ i, ∑ j, ‖C (B i) (B j)‖^2)/2
def skew (C : U →ₗ[ℂ] U →ₗ[ℂ] K) := ∀ x y, C x y = -C y x

def jp (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) :
    U →ₗ[ℂ] U →ₗ[ℂ] H where
  toFun x := (W (J x)).comp F
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def jf (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) :=
  jp W J F - (jp W J F).flip

def ce (R : K →ₗ[ℂ] ℂ) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) : U →ₗ[ℂ] U →ₗ[ℂ] ℂ where
  toFun x := R.comp (C x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem jf_skew (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) :
    skew (jf W J F) := by
  intro x y
  exact (neg_sub _ _).symm

theorem ce_skew (R : K →ₗ[ℂ] ℂ) {C : U →ₗ[ℂ] U →ₗ[ℂ] K} (h : skew C) :
    skew (ce R C) := by
  intro x y
  change R (C x y) = -R (C y x)
  rw [h, map_neg]

theorem mass_inv [FiniteDimensional ℂ U] [FiniteDimensional ℂ G]
    (B D : Basis4 U) (J : U →ₗ[ℂ] G) : mass B J = mass D J := by
  let V := stdOrthonormalBasis ℂ G
  have aux (A : Basis4 U) : mass A J = ∑ i, ‖LinearMap.adjoint J (V i)‖^2 := by
    unfold mass
    simp_rw [← V.sum_sq_norm_inner_right, ← LinearMap.adjoint_inner_left]
    rw [Finset.sum_comm]
    simp_rw [A.sum_sq_norm_inner_left]
  exact (aux B).trans (aux D).symm

theorem sq_inv [FiniteDimensional ℂ U] [FiniteDimensional ℂ K]
    (B D : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) : sq B C = sq D C := by
  unfold sq
  congr 1
  calc
    _ = ∑ i, ∑ j, ‖C (B i) (D j)‖^2 := Finset.sum_congr rfl fun i _ => mass_inv B D (C (B i))
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => mass_inv B D (C.flip (D j))

def pp (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) :=
  ‖C (B 0) (B 1)‖^2 + ‖C (B 2) (B 3)‖^2
def mm (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] K) :=
  ‖C (B 0) (B 2)‖^2 + ‖C (B 0) (B 3)‖^2 +
  ‖C (B 1) (B 2)‖^2 + ‖C (B 1) (B 3)‖^2
theorem diag {C : U →ₗ[ℂ] U →ₗ[ℂ] K} (h : skew C) (x : U) : C x x = 0 := by
  have hz : (2:ℂ) • C x x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h x x)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem split (B : Basis4 U) {C : U →ₗ[ℂ] U →ₗ[ℂ] K} (h : skew C) :
    sq B C = pp B C + mm B C := by
  unfold sq pp mm
  simp only [Fin.sum_univ_four,diag h,norm_zero,h (B 1) (B 0),h (B 2) (B 0),
    h (B 3) (B 0),h (B 2) (B 1),h (B 3) (B 1),h (B 3) (B 2),norm_neg]
  ring

end CF16
