import BFProj.Volume
import BFProj.Kernel
import PairAxis.Overlap

/-! In the inner four-dimensional space choose a basis which puts the
single functional ⟪dual v,C⟫ in two complementary pairs. For all four
remaining entries the overlap term disappears from the CAR identity. -/
noncomputable section
namespace BFProj
open Fock16 Holes16 Fields16 ParticleHole
open DeletionFock16 (pair pair_bound)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

theorem pure_cap (v : Ext) (hv : ‖v‖=1) (u : Out) (hu : ‖u‖=1)
    (z : ℝ) (hz : z=1-‖lower u v‖^2) (zl : 0 ≤ z) (zr : z ≤ 1/3)
    {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) :
    ‖form v x y‖ ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*‖x‖*‖y‖ := by
  by_cases a : x=0
  · simp [a]
  by_cases b : y=0
  · simp [b]
  have sg (t : Ext) (ht : grade 2 t) (w : ℝ) : grade 2 ((w:ℂ) • t) := by
    intro s d
    rw [PiLp.smul_apply,ht _ d,smul_zero]
  have o := PairAxis.projected_mul v hv u hu z hz zl zr (sg x hx ‖y‖) (sg y hy ‖x‖)
  rw [← form_apply,map_smul,map_smul,LinearMap.smul_apply,norm_smul,norm_smul,norm_smul,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)] at o
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr a) (norm_pos_iff.mpr b))
  linarith only [o]

theorem mixed_cap (v : Ext) (hv : ‖v‖=1) (gv : grade 4 v)
    (z : ℝ) (cut : ∀ u : Out, ‖lower u v‖^2 ≤ (1-z)*‖u‖^2)
    {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) (orth : ⟪dual v,x⟫_ℂ = 0) :
    ‖form v x y‖ ≤ Real.sqrt (1-2*z)*‖x‖*‖y‖ := by
  have ga := dual_grade (m:=2) v gv (by decide)
  have hz (u : Out) : z*‖u‖^2 ≤ ‖lower u (dual v)‖^2 := by
    rw [dual_lower,dual_norm]
    have p := pyth u v
    rw [hv,one_pow,mul_one] at p
    linarith only [p,cut u]
  have sq := PairAxis.overlap _ _ ga hx z hz
  rw [orth,norm_zero,dual_norm,hv] at sq
  have ub : ‖PairAxis.mul2 (dual v) x‖ ≤ Real.sqrt (1-2*z)*‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have le : 1-2*z ≤ Real.sqrt (1-2*z)^2 := by
      rcases le_total 0 (1-2*z) with p|p
      · exact le_of_eq (Real.sq_sqrt p).symm
      · exact p.trans (sq_nonneg _)
    linarith only [sq,mul_le_mul_of_nonneg_right le (sq_nonneg ‖x‖)]
  rw [form_apply,← pair_dual,PairAxis.link ga hx hy]
  exact (pair_bound _ _).trans (mul_le_mul_of_nonneg_right ub (norm_nonneg _))

abbrev Frame := CF16.Basis4 Inn
abbrev Rows := Inn →ₗ[ℂ] Inn →ₗ[ℂ] Ext

def left (D : Frame) (C : Rows) := ‖C (D 0) (D 1)‖
def right (D : Frame) (C : Rows) := ‖C (D 2) (D 3)‖
def mid (D : Frame) (C : Rows) := Real.sqrt (CF16.mm D C)

theorem mid_sq (D : Frame) (C : Rows) : mid D C ^ 2 = CF16.mm D C :=
  Real.sq_sqrt (by unfold CF16.mm; positivity)

theorem K_frame (X : X10) (hx : grade 4 X) (v : Ext) (hv : ‖v‖=1) (gv : grade 4 v)
    (pr : ∀ Y, ‖⟪TopMap16.top X,TopMap16.L Y⟫_ℂ‖ ≤ ‖TopMap16.top X‖ * ‖⟪v,Y⟫_ℂ‖)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2) (zl : 0 ≤ z) (zr : z ≤ 1/3)
    (cut : ∀ y : Out, ‖lower y v‖^2 ≤ (1-z)*‖y‖^2) :
    ∃ D : Frame, let C := Blocks16.C X
      Geom16.K X ≤ 2*((Real.sqrt z+Real.sqrt (4-3*z))/2)*left D C*right D C
        + Real.sqrt (1-2*z)*(mid D C)^2 := by
  let R : Ext →ₗ[ℂ] ℂ := innerₛₗ ℂ (dual v)
  let C := Blocks16.C X
  have sk := Blocks16.C_skew X
  obtain ⟨D,s₀₂,s₀₃,s₁₂,s₁₃⟩ :=
    VPositive16.frame (by simp)
      (CF16.ce R C) (CF16.ce_skew R sk)
  refine ⟨D,?_⟩
  have k : Geom16.K X ≤ ‖⟪v,PairAxis.cc X⟫_ℂ‖ := by
    rw [Geom16.K,BF16.projected,TopMap16.K,PairAxis.identify hx]
    rcases (norm_nonneg (TopMap16.top X)).eq_or_lt with z0|p
    · rw [← z0,div_zero];exact norm_nonneg _
    · rw [div_le_iff₀ p,mul_comm]
      exact pr _
  rw [volume_eq,CF16.volume_inv (form v) sk sk basis D] at k
  apply k.trans
  rw [CF16.volume]
  apply (CF16.triangle _ _ _ _ _ _).trans
  let a := (Real.sqrt z+Real.sqrt (4-3*z))/2
  let b := Real.sqrt (1-2*z)
  let c (i j : Fin 4) := C (D i) (D j)
  have g (i j : Fin 4) : grade 2 (c i j) := rotated_grade X hx _ _
  have p (i j l m : Fin 4) : ‖form v (c i j) (c l m)‖ ≤ a*‖c i j‖*‖c l m‖ :=
    pure_cap v hv u hu z hz zl zr (g i j) (g l m)
  have q (i j l m : Fin 4) (h : CF16.ce R C (D i) (D j)=0) :
      ‖form v (c i j) (c l m)‖ ≤ b*‖c i j‖*‖c l m‖ :=
    mixed_cap v hv gv z cut (g i j) (g l m) h
  have bn : 0 ≤ b := Real.sqrt_nonneg _
  rw [mid_sq]
  unfold left right CF16.mm
  change _ ≤ 2*a*‖c 0 1‖*‖c 2 3‖ + b*(‖c 0 2‖^2+‖c 0 3‖^2+‖c 1 2‖^2+‖c 1 3‖^2)
  change ‖form v (c 0 1) (c 2 3)‖ + ‖form v (c 2 3) (c 0 1)‖ +
      ‖form v (c 0 2) (c 1 3)‖ + ‖form v (c 1 3) (c 0 2)‖ +
      ‖form v (c 0 3) (c 1 2)‖ + ‖form v (c 1 2) (c 0 3)‖ ≤ _
  linarith only [p 0 1 2 3,p 2 3 0 1,q 0 2 1 3 s₀₂,q 1 3 0 2 s₁₃,
    q 0 3 1 2 s₀₃,q 1 2 0 3 s₁₂,mul_nonneg bn (sq_nonneg (‖c 0 2‖-‖c 1 3‖)),
    mul_nonneg bn (sq_nonneg (‖c 0 3‖-‖c 1 2‖))]

#print axioms pure_cap
#print axioms mixed_cap
#print axioms K_frame
end BFProj
