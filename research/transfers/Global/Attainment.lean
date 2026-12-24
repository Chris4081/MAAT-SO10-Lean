import Global.Slater
import Global.Yang

/-! Explicit representatives among the 210 complex amplitudes.
    Sharp affine majorization does not assert attainability at interior purities. -/
noncomputable section
namespace AffineAttainment
open Fock16 Finset Purity16 Paper16 Slater YangOrbit
open scoped ComplexConjugate
set_option maxHeartbeats 2600000

def idFrame : Orbit16.Matrix10 := fun i j => if i = j then 1 else 0

theorem id_unitary : Unitary16.Unitary idFrame := by
  intro i j
  simp [idFrame,apply_ite (conj : ℂ → ℂ),eq_comm]

theorem id_move (x : Input) : Cut16.move idFrame x = x := by
  have act (ψ : State) : Unitary16.act idFrame ψ = ψ := by
    funext a
    rw [Unitary16.act, sum_eq_single a]
    · simp [idFrame]
    · intro b _ ne
      obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun h => ne (funext h).symm)
      rw [prod_eq_zero (mem_univ i) (show idFrame (a i) (b i) = 0 from if_neg hi),zero_mul]
    · simp
  rw [Cut16.move,act,compress_tensor]

theorem slater_witness :
    ∃ x : Input, ∑ i, ‖x i‖^2 = 1 ∧ SlaterOrbit x ∧ P₁ x = 1/4 ∧ P₂ x = 1/6 := by
  let y := Purity16.mono blade 1
  let x := read y
  have hy : grade 4 y := by
    intro s ne
    rw [show y s = _ from mono_at _ _ _,if_neg (show s ≠ blade from
      fun e => ne (by rw [e];decide))]
  have e : load x = y := load_read _ hy
  have u : ∑ i, ‖x i‖^2 = 1 := by
    rw [← load_norm,e,EuclideanSpace.norm_sq_eq,sum_eq_single blade]
    · simp [y,mono_at]
    · intro s _ ne; simp [y,mono_at,ne]
    · simp
  have h : SlaterOrbit x := by
    refine ⟨idFrame,id_unitary,?_⟩
    rw [id_move,e]
    intro s ne
    simp [y,mono_at,ne]
  exact ⟨x,u,h,(orbit_iff _ u).mpr h,two_body _ u h⟩

theorem yang_witness :
    ∃ x : Input, ∑ i, ‖x i‖^2 = 1 ∧ Yang x ∧ P₁ x = 1/10 ∧ P₂ x = 1/12 := by
  let z : ℂ := Real.sqrt (1/10)
  have hz : ‖z‖^2 = 1/10 := by
    unfold z; rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  let y := YangOrbit.representative z
  let x := read y
  have hb : ∀ s ∈ blades, s.card = 4 := by decide +kernel
  have hy : grade 4 y := by
    intro s ne
    exact if_neg (show s ∉ blades from fun h => ne (hb s h))
  have e : load x = y := load_read _ hy
  have u : ∑ i, ‖x i‖^2 = 1 := by
    rw [← load_norm,e,EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ blades)
      (by intro s _ ne; simp [y,YangOrbit.representative,ne])]
    rw [sum_congr rfl (show ∀ s ∈ blades, ‖y s‖^2 = 1/10 from
        fun s hs => by simp [y,YangOrbit.representative,hs,hz]),sum_const, show blades.card = 10 by decide]
    norm_num
  have h : Yang x := ⟨idFrame,z,id_unitary,hz,by rw [id_move,e]⟩
  exact ⟨x,u,h,endpoint x u h⟩

def Majorizes (a b : ℝ) : Prop :=
  ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₂ x ≤ a + b * P₁ x

/-- At each point of the physical interval, the line through the two
    witnesses gives the least value of any affine upper bound. -/
theorem least_affine (p : ℝ) (hl : 1/10 ≤ p) (hr : p ≤ 1/4) :
    IsLeast {q : ℝ | ∃ a b, Majorizes a b ∧ q = a + b * p} ((1 + 20*p)/36) := by
  constructor
  · refine ⟨1/36,20/36,?_,by ring⟩
    intro x h
    linarith only [CPair.affine x h]
  · rintro q ⟨a,b,h,rfl⟩
    obtain ⟨x,hx,_,px,qx⟩ := yang_witness
    obtain ⟨y,hy,_,py,qy⟩ := slater_witness
    have l := h x hx
    have r := h y hy
    rw [px,qx] at l
    rw [py,qy] at r
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hl)]

#print axioms slater_witness
#print axioms yang_witness
#print axioms least_affine
end AffineAttainment
