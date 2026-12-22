import Factors
import Mixed
noncomputable section
namespace SharedJ
set_option maxHeartbeats 3200000
-- A permutation of all 80 inputs, with one full pair in each z-row.
-- Rows with no full pair have a unique output for each vacant pair position.
def input {b m n : ℕ} (h : Fin b → ℂ) (z : Fin n → Fin m → ℂ) :=
  mass h + ∑ i, mass (z i)
def output {b m n : ℕ} (op : (Fin m → ℂ) → (Fin m → ℂ) → ℝ)
    (a : Fin b → Fin 4 → ℂ) (l : Fin n → Fin m → ℂ)
    (h : Fin b → ℂ) (z : Fin n → Fin m → ℂ) :=
  (∑ i, ∑ j, ‖a i j * h i‖^2) + ∑ i, op (l i) (z i)

theorem group {b m n : ℕ} (op : (Fin m → ℂ) → (Fin m → ℂ) → ℝ)
    (a : Fin b → Fin 4 → ℂ) (l : Fin n → Fin m → ℂ)
    (h : Fin b → ℂ) (z : Fin n → Fin m → ℂ) (k : ℝ) (hk : 1 ≤ k)
    (ha : ∀ i, mass (a i) ≤ 1) (hl : ∀ i, mass (l i) ≤ 1)
    (bound : ∀ x y, mass x ≤ 1 → op x y ≤ k*mass y) :
    output op a l h z ≤ k*input h z := by
  unfold output input
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · have hn : 0 ≤ mass h := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply le_trans _ (le_mul_of_one_le_left hn hk)
    exact Finset.sum_le_sum fun i _ => single _ _ (ha i)
  · exact Finset.sum_le_sum fun i _ => bound _ _ (hl i)

structure Sector (b m n : ℕ) where
  a : Fin b → Fin 4 → ℂ
  l : Fin n → Fin m → ℂ
  h : Fin b → ℂ
  z : Fin n → Fin m → ℂ
  ha : ∀ i, mass (a i) ≤ 1
  hl : ∀ i, mass (l i) ≤ 1

def Sector.m {b m n : ℕ} (S : Sector b m n) := input S.h S.z
def Sector.val {b m n : ℕ} (S : Sector b m n)
    (op : (Fin m → ℂ) → (Fin m → ℂ) → ℝ) := output op S.a S.l S.h S.z
theorem Sector.nn {b m n : ℕ} (S : Sector b m n) : 0 ≤ S.m := by
  unfold Sector.m input mass
  exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

-- 4+6*2 = 16, 24+8*3 = 48, 12+1*4 = 16.
theorem three (U : Sector 4 2 6) (V : Sector 24 3 8) (T : Sector 12 4 1) :
    U.val out2 + V.val out3 + T.val out4 ≤ U.m + 4/3*V.m + 3/2*T.m := by
  have x : U.val out2 ≤ 1 * U.m := group _ _ _ _ _ 1 le_rfl U.ha U.hl factor2
  have y : V.val out3 ≤ 4/3 * V.m := group _ _ _ _ _ _ (by norm_num) V.ha V.hl factor3
  have z : T.val out4 ≤ 3/2 * T.m := group _ _ _ _ _ _ (by norm_num) T.ha T.hl factor4
  linarith only [x,y,z]

theorem on_sectors (U : Sector 4 2 6) (V : Sector 24 3 8) (T : Sector 12 4 1)
    (d f x y : ℝ) (hd : d=U.m+V.m+T.m) (hf : 0 ≤ f)
    (hx : x^2=U.m) (hy : y^2=T.m) (pair : f ≤ 2*x*y+V.m) :
    8*d*(U.val out2+V.val out3+T.val out4)+f^2 ≤ 12*d^2 :=
  Cloud91561.defect d U.m V.m T.m f _ x y U.nn V.nn T.nn hd hf hx hy pair (three U V T)

#print axioms group
#print axioms three
#print axioms on_sectors
end SharedJ
