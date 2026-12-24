import FermionGeometry.CFNormal16
import FermionGeometry.DeletionFock16
noncomputable section
namespace CFFock16
open Fock16 CF16
open DeletionFock16 (pair pair_bound)
set_option maxHeartbeats 4800000
abbrev Out := H (Fin 6)
abbrev Ext := V (Fin 6)
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

-- The first argument of pair has outer degree 4 in these two formulae.
-- Crossing J's outer index past F's inner index gives the minus sign.
def z (B : Basis4 U) (J : U →ₗ[ℂ] Ext) (F : U →ₗ[ℂ] Out) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) :=
  -2 * (volume pair (jf Fock16.C J F) C B).re

def eta (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) :=
  Real.sqrt (sq B (ce (pair E) C))

def y (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) (FF : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :=
  Real.sqrt (sq B ((2:ℂ) • ce (pair E) C + FF))

def yp (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) (FF : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :=
  Real.sqrt (sq B ((1.1661:ℂ) • ce (pair E) C + FF))

-- For degree three, pair differs by a minus sign from the volume product.
-- This cancels the sign from moving three outer indices past one inner index.
def ff (F : U →ₗ[ℂ] Out) : U →ₗ[ℂ] U →ₗ[ℂ] ℂ := jf pair F F

theorem tri (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) (FF : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    y B C E FF ≤ yp B C E FF + 0.8339*eta B C E :=
  triangle_sq B (ce (pair E) C) FF

theorem scaled_y (B : Basis4 U) (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) (FF : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    y B ((0.897:ℂ) • C) ((0.65:ℂ) • E) FF = yp B C E FF := by
  have eq : (2:ℂ) • ce (pair ((0.65:ℂ) • E)) ((0.897:ℂ) • C)
      = (1.1661:ℂ) • ce (pair E) C := by
    ext x y : 2
    change 2 * pair ((0.65:ℂ) • E) ((0.897:ℂ) • C x y) = 1.1661 * pair E (C x y)
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  unfold y yp
  rw [eq]

theorem scaled_z (B : Basis4 U) (J : U →ₗ[ℂ] Ext) (F : U →ₗ[ℂ] Out)
    (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) :
    z B J F ((0.897:ℂ) • C) = 0.897 * z B J F C := by
  let Q := jf Fock16.C J F
  have eq : volume pair Q ((0.897:ℂ) • C) B = (↑(0.897:ℝ):ℂ) * volume pair Q C B := by
    simp only [volume,LinearMap.smul_apply,map_smul,smul_eq_mul]
    norm_num
    ring
  unfold z
  rw [eq,Complex.re_ofReal_mul]
  ring

variable [FiniteDimensional ℂ U]

theorem mixed (B : Basis4 U) (J : U →ₗ[ℂ] Ext) (F : U →ₗ[ℂ] Out)
    (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) {d z₀ η : ℝ}
    (hJ : mass B J = 1) (hF : mass B F = 1) (hC : CF16.skew C)
    (hd : 0 ≤ d) (hη : η^2=sq B (ce (pair E) C))
    (hz : z₀^2 ≤ 4*d*‖volume pair (jf Fock16.C J F) C B‖^2) :
    Mixed (sq B C) d (‖E‖^2) (top B J) z₀ η := by
  apply CF16.mixed B Fock16.C J F (pair E) C pair hJ hF hC
  · exact Fock16.bound
  · intro x
    rw [Real.sqrt_sq (norm_nonneg E)]
    exact pair_bound E x
  · exact pair_bound
  · exact hd
  · exact sq_nonneg _
  · exact hη
  · exact hz

theorem raw (B D : Basis4 U) (J : U →ₗ[ℂ] Ext) (F : U →ₗ[ℂ] Out)
    (C : U →ₗ[ℂ] U →ₗ[ℂ] Out) (E : Out) (hJ : mass B J = 1) (hC : CF16.skew C) :
    Mixed (sq B C) (mass B F) (‖E‖^2) (top D J) (z B J F C) (eta B C E) := by
  obtain ⟨F',hF',hh⟩ := normalization B F
  have hd : 0 ≤ mass B F := by unfold mass;positivity
  rw [sq_inv B D C]
  refine mixed D J F' C E ((mass_inv D B J).trans hJ) ((mass_inv D B F').trans hF') hC hd ?_ ?_
  · unfold eta
    rw [Real.sq_sqrt (by unfold CF16.sq;positivity),sq_inv B D]
  · have eq : volume pair (jf Fock16.C J F) C B =
        (↑(Real.sqrt (mass B F)):ℂ) * volume pair (jf Fock16.C J F') C B := by
      conv_lhs => rw [hh]
      exact volume_scale _ _ _ _ _ _ _
    let a := volume pair (jf Fock16.C J F) C B
    have est : a.re^2 ≤ ‖a‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm a) _
    unfold a at est
    rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt hd,volume_inv pair (jf_skew Fock16.C J F') hC B D] at est
    unfold z
    rw [eq]
    linarith only [est]

end CFFock16
