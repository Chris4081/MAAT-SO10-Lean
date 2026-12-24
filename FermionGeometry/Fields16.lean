import FermionGeometry.Small16
import FermionGeometry.Cost16
noncomputable section
namespace Fields16
open Fock16 Slices16 DeletionFock16 Holes16
open scoped InnerProductSpace
set_option maxHeartbeats 5500000
abbrev X10 := H (Fin 10)
abbrev Inn := V (Fin 4)
abbrev basis := Blocks16.B
def amp (X : X10) := row X Finset.univ ∅
def outer (X : X10) := row X ∅
def bvec (X : X10) (i : Fin 4) : Out :=
  WithLp.toLp 2 fun j => (-1:ℂ)^i.val * row X {i}ᶜ {j}
def vac : Ext := EuclideanSpace.single ∅ (1:ℂ)

theorem pvac (x : Ext) : pair vac x = Phi16.vol x := by
  rw [pair_formula,Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · simp [vac,phase]
    rfl
  · intro s _ h
    simp [vac,EuclideanSpace.single_apply,h]

theorem put_vac (i : Fin 6) : put i vac = EuclideanSpace.single {i} 1 := by
  ext s : 1
  by_cases h : i ∈ s
  · have eq : s.erase i = ∅ ↔ s = {i} := by
      constructor
      · intro hz
        rw [← Finset.insert_erase h,hz];rfl
      · intro a;rw [a];simp
    rw [put_at,if_pos h,vac,EuclideanSpace.single_apply,EuclideanSpace.single_apply]
    simp only [eq]
    by_cases v : s={i}
    · subst s; simp [sg]
    · simp [v]
  · have n : s ≠ {i} := fun a => h (by rw [a];simp)
    rw [put_at,if_neg h,EuclideanSpace.single_apply,if_neg n]

theorem scalar {X : X10} (hx : grade 4 X) : row X Finset.univ = amp X • vac := by
  have g : grade 0 (row X Finset.univ) := by simpa using grade_row hx Finset.univ
  ext s : 1
  by_cases h : s=∅
  · subst s; simp [amp,vac]
  · rw [g s (by simpa using h)]
    simp [vac,EuclideanSpace.single_apply,h]

theorem vector {X : X10} (hx : grade 4 X) (i : Fin 4) :
    row X {i}ᶜ = ((-1:ℂ)^i.val) • create (bvec X i) vac := by
  have g : grade 1 (row X {i}ᶜ) := by simpa [Finset.card_compl] using grade_row hx {i}ᶜ
  ext s : 1
  rw [PiLp.smul_apply,smul_eq_mul]
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,PiLp.smul_apply,
    smul_eq_mul,put_vac,EuclideanSpace.single_apply]
  by_cases h : s.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [if_true,mul_one]
      change _ = _ * ((-1:ℂ)^i.val * _)
      rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
    · intro l _ hl
      simp [Ne.symm hl]
  · rw [g s h, Finset.sum_eq_zero]
    · simp
    · intro j _
      rw [if_neg (fun eq => h (by rw [eq];simp)),mul_zero]

theorem massA {X : X10} (hx : grade 4 X) :
    mass first X 0 = ‖amp X‖^2 := Blocks16.mass_amp hx

theorem massB {X : X10} (hx : grade 4 X) :
    mass first X 1 = Phi16.bmass (bvec X) := Blocks16.mass_bvec hx

theorem bscaled (X : X10) (i : Fin 4) : bvec (scaled first X) i = (0.48:ℂ) • bvec X i := by
  ext j : 1
  change _ * row (scaled first X) {i}ᶜ {j} =
    (0.48:ℂ)*((-1:ℂ)^i.val * row X {i}ᶜ {j})
  rw [row_scaled,PiLp.smul_apply,smul_eq_mul]
  norm_num [Finset.card_compl,wt]
  ring

theorem grade_scaled {X : X10} (hx : grade 4 X) : grade 4 (scaled first X) := by
  intro s h
  change _ * X s = 0
  rw [hx _ h,mul_zero]

end Fields16
