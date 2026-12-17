import MAATSO10.Rows

noncomputable section
namespace MAAT

def dirs : Fin 4 → Four := ![y₀,y₁,ypm 1,ypm (-1)]
def invariants4 : Fin 4 → Four → ℝ :=
  ![angular 1 0 0 0,angular 0 1 0 0,angular 0 0 1 0,angular 0 0 0 1]
def measured : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j => row 1 (invariants4 j) (dirs i) / N (dirs i))

theorem dirs_norm : ∀ i, N (dirs i) = (![1,1,2,2] : Fin 4 → ℝ) i := by
  have a : N y₀ = 1 := congrArg Prod.fst vAdata
  have b : N y₁ = 1 := congrArg Prod.fst vBdata
  have p : ypm 1 = integerForm vCf := by
    funext i
    simp only [ypm,line,single,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vCf]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have m : ypm (-1) = integerForm vDf := by
    funext i
    simp only [ypm,line,single,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vDf]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hp : N (ypm 1) = 2 := by rw [p]; exact congrArg Prod.fst vCdata
  have hm : N (ypm (-1)) = 2 := by rw [m]; exact congrArg Prod.fst vDdata
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact hp
  · exact hm

theorem measured_eq : measured = curvatureMatrix.map (Int.castRingHom ℝ) := by
  have ha (d p z w : ℝ) := (probe_table 1 d p z w).1
  have hb (d p z w : ℝ) := (probe_table 1 d p z w).2.1
  have hc (d p z w : ℝ) := (probe_table 1 d p z w).2.2.1
  have hd (d p z w : ℝ) := (probe_table 1 d p z w).2.2.2
  ext i j
  rw [measured,Matrix.of_apply,dirs_norm]
  fin_cases i <;> fin_cases j <;> norm_num [invariants4,dirs,curvatureMatrix,ha,hb,hc,hd]

theorem measured_det : measured.det = -2304 := by
  rw [measured_eq]
  change ((Int.castRingHom ℝ).mapMatrix curvatureMatrix).det = _
  rw [← RingHom.map_det,curvature_det]; norm_num

def patterns : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1.val+p.2.1.val+p.2.2.val=4 ∧ p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.2.1

theorem graph_count : patterns.card = 4 := by decide +kernel

end MAAT
