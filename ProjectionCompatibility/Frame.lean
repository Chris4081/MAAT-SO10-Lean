import ProjectionCompatibility.Contract
import ProjectionCompatibility.Scalar
namespace FullPf
open Matrix Finset PCT.Winkel
noncomputable section
variable {K M I : Type*} [RCLike K] [Fintype M] [Fintype I] {r : ℕ}

lemma Short.row [DecidableEq I] {D : Matrix I M K} (h : Short D) (i : I) :
    sq (D i) ≤ 1 := by
  have hh := h (Pi.single i 1)
  rw [single_one_vecMul] at hh
  exact hh.trans (by simp [sq,Pi.single_apply,apply_ite norm,ite_pow])

lemma mass_mon (d : Fin r → ℝ) :
    mass (mon (coWeight K d)) = 2 * omitSum univ (fun j => (d j)^2) := by
  unfold mass
  simp_rw [mon_sq,coWeight_sq]
  rw [Fintype.sum_prod_type,omitSum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [two_mul]

lemma block_value (d : Fin r → ℝ) : ‖pf (blocks (K:=K) d)‖^2 = ∏ j, (d j)^2 := by
  change ‖pf (J (fun i => (d i:K)))‖^2 = _
  rw [J_pf,norm_prod,← prod_pow]; simp

lemma block_short {d : Fin r → ℝ} (h : Short (blocks (K:=K) d)) (i : Fin r) :
    (d i)^2 ∈ Set.Icc (0:ℝ) 1 := by
  have he := h.entry (i,false) (i,true)
  exact ⟨sq_nonneg _,by simpa [block_entry] using he⟩

variable [DecidableEq M] {D : Matrix M M K} {U : Matrix (Rows r) M K}

def outside (D : Matrix M M K) (U : Matrix (Rows r) M K) : Matrix (Rows r) M K :=
  Matrix.of fun i j => cof D U i j - g D U * star (U i j)

theorem frame_split (D : Matrix M M K) (hu : U * Uᴴ = 1) (i : Rows r) :
    sq (cof D U i) = ‖g D U‖^2 + sq (outside D U i) := split_cof D U hu i

theorem frame_sum (D : Matrix M M K) (hu : U * Uᴴ = 1) :
    mass (cof D U) = (2*r:ℕ) * ‖g D U‖^2 + mass (outside D U) := by
  unfold mass
  simp_rw [frame_split D hu]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp [Rows, Nat.mul_comm]

theorem short_frame (hD : Dᵀ = -D) (h : Short D) (hu : U * Uᴴ = 1) :
    (∀ i, sq (cof D U i) ≤ 1) ∧ 2*‖g D U‖^2 + mass (outside D U) ≤ 2 := by
  obtain ⟨d,W,_,hw,_,hb⟩ := full_normal _ (flip D hD U U)
  let A := Wᴴ
  have ha : Aᴴ * A = 1 := by unfold A; rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm]; exact hw
  have hf : A * U * (A * U)ᴴ = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul,
        Matrix.mul_eq_one_comm]; exact ha
  have he : A * U * D * (A * U)ᵀ = blocks d := by
    rw [transpose_mul,← Matrix.mul_assoc]
    simpa only [A,Matrix.mul_assoc] using hb
  have hd := block_short (K:=K) (d:=d) (by
    rw [← he]; exact ((short_rows hf).mul h).mul (short_cols (tr_orth hf)))
  have ht : Short (mon (coWeight K d)) := by
    apply short_mon
    intro i
    rw [coWeight_sq]
    exact prod_le_one (fun j _ => (hd j).1) (fun j _ => (hd j).2)
  have hc := block_cof hD _ d he
  have hs := (short_rows hf).mul h
  constructor
  · have hh : Short (Aᵀ * cof D (A * U)) := by
      rw [hc]
      exact (short_rows (tr_orth' ha)).mul (ht.mul hs)
    rw [cof_change] at hh
    intro i
    have hh' : sq (A.det • cof D U i) ≤ 1 := hh.row i
    simpa [sq_smul,norm_det ha] using hh'
  · have hv : ‖g D U‖^2 = ∏ j, (d j)^2 := by
      have hh := congrArg (fun z : K => ‖z‖^2) (g_left D U A)
      dsimp only at hh
      rw [norm_mul,norm_det ha,one_mul] at hh
      rw [← hh,g,he,block_value]
    have hm := hs.mass_le (mon (coWeight K d))
    rw [← hc, mass_cof_change D U ha, mass_mon,frame_sum D hu,hv] at hm
    have hh := cube univ (fun j => (d j)^2) hd
    rw [card_univ,Fintype.card_fin] at hh
    rw [hv]
    push_cast at hm
    linarith only [hm,hh]
end
end FullPf
