import FermionGeometry.Cut16
import FermionGeometry.DeleteSigns16

/- Complex pair creation and its Hermitian adjoint. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2600000
abbrev Form := Orb → Orb → ℂ
def Alt (w : Form) := ∀ i j, w i j = -w j i
def wt (w : Form) := (∑ i, ∑ j, ‖w i j‖^2)/2
def row (w : Form) (i : Orb) : V Orb := WithLp.toLp 2 (w i)
def up (w : Form) (i : Orb) := create (row w i)
def dn (w : Form) (i : Orb) := lower (row w i)
def make (w : Form) (X : Space) := (2:ℂ)⁻¹ • ∑ i, put i (up w i X)
def kill (w : Form) (X : Space) := (2:ℂ)⁻¹ • ∑ i, dn w i (take i X)

theorem ups (w : Form) (i : Orb) (X : Space) :
    up w i X = ∑ j, w i j • put j X := by simp [up,create,row]

theorem dns (w : Form) (i : Orb) (X : Space) :
    dn w i X = ∑ j, conj (w i j) • take j X := by simp [dn,lower,row]

theorem right (i : Orb) (x y : Space) : ⟪x,put i y⟫_ℂ = ⟪take i x,y⟫_ℂ := by
  rw [← inner_conj_symm,adj,inner_conj_symm]

theorem dual (w : Form) (x y : Space) :
    ⟪make w x,y⟫_ℂ = ⟪x,kill w y⟫_ℂ := by
  simp only [make,kill,inner_smul_left,inner_smul_right,sum_inner,inner_sum,adj,
    up,dn,ca,map_inv₀,map_ofNat]

theorem tl (w : Form) (i j : Orb) (x : Space) :
    take i (up w j x) = w j i • x - up w j (take i x) := by
  simp only [ups,map_sum,map_smul,car',smul_sub,Finset.sum_sub_distrib,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem comm {w : Form} (hw : Alt w) (i : Orb) (x : Space) :
    take i (make w x) = make w (take i x) + up w i x := by
  have hx (j : Orb) : take i (put j (up w j x)) =
      (if i = j then up w j x else 0) +
      (w i j • put j x + put j (up w j (take i x))) := by
    rw [car',tl,hw j i,map_sub,map_smul,neg_smul]; abel
  simp only [make,map_smul,map_sum,hx,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,← ups]
  module

theorem commute_energy {w : Form} (hw : Alt w) (x : Space) :
    ‖make w x‖^2 + ∑ i, ‖dn w i x‖^2 = ‖kill w x‖^2 + wt w * ‖x‖^2 := by
  have aux (i : Orb) :
      ⟪up w i x,make w (take i x)⟫_ℂ =
      ⟪kill w x,dn w i (take i x)⟫_ℂ +
        ∑ j, conj (w i j) * ⟪x,up w j (take i x)⟫_ℂ := by
    rw [ups,dns,sum_inner,inner_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have d (z : Space) : ⟪x,make w z⟫_ℂ = ⟪kill w x,z⟫_ℂ := by
      rw [← inner_conj_symm,dual,inner_conj_symm]
    rw [inner_smul_left,inner_smul_right,adj,comm hw,inner_add_right,d,mul_add]
  have neg : (∑ i, ∑ j, conj (w i j) * ⟪x,up w j (take i x)⟫_ℂ) =
      -∑ j, ⟪dn w j x,dn w j x⟫_ℂ := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e (y : Space) : ⟪x,up w j y⟫_ℂ = ⟪dn w j x,y⟫_ℂ := by
      rw [← inner_conj_symm,up,ca,inner_conj_symm];rfl
    conv_rhs => arg 1; rhs; rw [dns]
    simp only [inner_sum,inner_smul_right,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e,hw i j,map_neg,neg_mul]
  have hh : ⟪make w x,make w x⟫_ℂ = (2:ℂ)⁻¹ *
      (∑ i, (⟪up w i x,make w (take i x)⟫_ℂ + ⟪up w i x,up w i x⟫_ℂ)) := by
    conv_lhs => lhs; unfold make
    simp only [inner_smul_left,map_inv₀,map_ofNat,sum_inner,adj,comm hw,inner_add_right]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => aux i)
  rw [Finset.sum_add_distrib,neg,← inner_sum] at he
  have h₁ : ⟪kill w x,∑ i, dn w i (take i x)⟫_ℂ = 2 * ⟪kill w x,kill w x⟫_ℂ := by
    conv_rhs => rhs;rhs;unfold kill
    rw [inner_smul_right];ring
  rw [Finset.sum_add_distrib,he,h₁] at hh
  have eq : ‖make w x‖^2 = (2:ℝ)⁻¹ * (2 * ‖kill w x‖^2 + -∑ i, ‖dn w i x‖^2 +
      ∑ i, ‖up w i x‖^2) := by
    simp only [inner_self_eq_norm_sq_to_K] at hh
    apply Complex.ofReal_injective
    push_cast
    exact hh
  have r (i : Orb) : ‖up w i x‖^2 + ‖dn w i x‖^2 = (∑ j, ‖w i j‖^2)*‖x‖^2 := by
    have q := pyth (row w i) x
    rw [EuclideanSpace.norm_sq_eq (row w i)] at q
    exact q
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => r i
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at a
  unfold wt
  linarith only [a,eq]
end CPair
