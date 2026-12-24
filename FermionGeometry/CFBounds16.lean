import FermionGeometry.CFCore16
import FermionGeometry.CFFrame16
noncomputable section
namespace CF16
open VPositive16
set_option maxHeartbeats 6500000
variable {U E G H K : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def rows (B : Basis4 U) (J : U →ₗ[ℂ] G) : Rows G :=
  ⟨J (B 0),J (B 1),J (B 2),J (B 3)⟩

theorem rows_mass (B : Basis4 U) (J : U →ₗ[ℂ] G) :
    VPositive16.mass (rows B J) = mass B J := by
  simp [VPositive16.mass,rows,mass,left,right,Fin.sum_univ_four,add_assoc]

theorem rows_prod (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E)
    (B : Basis4 U) :
    sq B (jf W J F) = product (fun x y => W x y) (rows B J) (rows B F) := by
  rw [CF16.split B (jf_skew W J F)]
  unfold pp mm product
  simp only [add_assoc]
  rfl

theorem joint_pure (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) (D : Basis4 U)
    (hJ : mass D J = 1) (hF : mass D F = 1) :
    2*pp D (jf W J F) + mm D (jf W J F) ≤ 2 := by
  let j := rows D J
  let f := rows D F
  let w := fun a b => W a b
  have x := (rows_mass D J).trans hJ
  have y := (rows_mass D F).trans hF
  have r := four w cap j f x
  have t := congrArg (fun z => z * VPositive16.mass f) x
  have s : sq D (jf W J F) = product w j f := rows_prod W J F D
  rw [CF16.split D (jf_skew W J F)] at s
  change VPositive16.mass f = 1 at y
  have p : pp D (jf W J F) =
      wedgeNorm w j.a j.b f.a f.b + wedgeNorm w j.c j.d f.c f.d := rfl
  change VPositive16.mass j * VPositive16.mass f = 1 * VPositive16.mass f at t
  unfold VPositive16.mass left right at r t y
  unfold dotL dotR at r
  linarith only [s,p,r,t,y,one w cap j.a j.b f.a f.b,one w cap j.c j.d f.c f.d,
    sq_nonneg (‖j.a‖*‖f.a‖-‖j.b‖*‖f.b‖),
    sq_nonneg (‖j.c‖*‖f.c‖-‖j.d‖*‖f.d‖),
    sq_nonneg (‖j.a‖*‖f.c‖-‖j.c‖*‖f.a‖),
    sq_nonneg (‖j.b‖*‖f.c‖-‖j.c‖*‖f.b‖),
    sq_nonneg (‖j.a‖*‖f.d‖-‖j.d‖*‖f.a‖),
    sq_nonneg (‖j.b‖*‖f.d‖-‖j.d‖*‖f.b‖)]

theorem joint_top (W : G →ₗ[ℂ] E →ₗ[ℂ] H) (cap : ∀ a b, ‖W a b‖ ≤ ‖a‖*‖b‖)
    (J : U →ₗ[ℂ] G) (F : U →ₗ[ℂ] E) (B : Basis4 U)
    (hJ : mass B J = 1) (hF : mass B F = 1) :
    sq B (jf W J F) ≤ 1+Real.sqrt (top B J*(1-top B J)) := by
  let j := rows B J
  let f := rows B F
  let w := fun a b => W a b
  have x : VPositive16.mass j = 1 := (rows_mass B J).trans hJ
  have y : VPositive16.mass f = 1 := (rows_mass B F).trans hF
  have r := four w cap j f x
  rw [rows_prod]
  change product w j f ≤ 1+Real.sqrt (left j*(1-left j))
  rw [y] at r
  apply r.trans
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  have l : (dotL j f)^2 ≤ left j * left f := by
    unfold dotL left
    linarith only [sq_nonneg (‖j.a‖*‖f.b‖-‖j.b‖*‖f.a‖)]
  have w' : (dotR j f)^2 ≤ right j * right f := by
    unfold dotR right
    linarith only [sq_nonneg (‖j.c‖*‖f.d‖-‖j.d‖*‖f.c‖)]
  unfold VPositive16.mass at x y
  have t : 4*left f*right f ≤ 1 := by
    linarith only [congrArg (fun z : ℝ => z^2) y,sq_nonneg (left f-right f)]
  rw [show 1-left j=right j by linarith]
  linarith only [mul_le_mul l w' (sq_nonneg _) (by unfold left;positivity),
    mul_le_mul_of_nonneg_right t (show 0 ≤ left j * right j by unfold left right;positivity)]

end CF16
