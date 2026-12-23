import ProjectionCompatibility.JointFrame
import ProjectionCompatibility.Normalize
import ProjectionCompatibility.Reduction
import ProjectionCompatibility.Sharp
namespace FullPf
open Matrix Finset PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] [DecidableEq M] {r k : ℕ}

theorem reduce_frame {F : Matrix (Rows r) M K} {D : Matrix M M K}
    (hF : mass F = 1) (hg : g D F ≠ 0) :
    ∃ (x : Rows r → ℝ) (U : Matrix (Rows r) M K), U * Uᴴ = 1 ∧
      (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧
      ‖g D F‖^2 = (∏ i, x i) * ‖g D U‖^2 ∧
      mass (cof D F) = (∏ i, x i) * ∑ i, sq (cof D U i) * (1/x i) := by
  obtain ⟨A,x,ha,hx⟩ := diagonalize F
  have he : ‖g D (A * F)‖ = ‖g D F‖ := by rw [g_left,norm_mul,norm_det ha,one_mul]
  have hne : g D (A * F) ≠ 0 := norm_pos_iff.mp (he.symm ▸ norm_pos_iff.mpr hg)
  have hp (i) : 0 < x i := (row_masses hx i) ▸ row_positive hne i
  obtain ⟨U,hu,h⟩ := split_rows hx hp
  refine ⟨x,U,hu,hp,?_,?_,?_⟩
  · simp_rw [← row_masses hx]
    exact (mass_left ha F).trans hF
  · rw [← he,← h,g_left,norm_mul,mul_pow,dil_norm x hp]
  · rw [← mass_cof_change D F ha,← h,dil_cof D U x hp]

def base (k : ℕ) := √(((k:ℝ)+1)^(k+1))
lemma base_pos (k : ℕ) : 0 < base k := by unfold base; positivity
lemma base_sq (k : ℕ) : (base k)^2 = ((k:ℝ)+1)^(k+1) := Real.sq_sqrt (by positivity)
lemma peak (k : ℕ) : psi k (tip k) = (base k)^2 * (1/((k:ℝ)+2))^(k+2) := by
  rw [psi,tip,base_sq,show 1-1/((k:ℝ)+2) = ((k:ℝ)+1)*(1/((k:ℝ)+2)) by field_simp;ring,
    mul_pow,pow_succ _ (k+1)]
  ring

lemma row_count (r : ℕ) : Fintype.card (Rows r) = 2*r := by simp [Rows,Nat.mul_comm]

variable {F : Matrix (Rows r) M K} {D : Matrix M M K} {m : ℝ}

omit [DecidableEq M] in
theorem value_bound (hk : k+2 = 2*r) (hs : Selected D r m) (hF : mass F = 1) :
    (base k / m * ‖g D F‖)^2 ≤ psi k (tip k) := by
  classical
  rw [peak]
  by_cases hg : g D F = 0
  · rw [hg,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨x,U,hu,hp,hx,hg',_⟩ := reduce_frame hF hg
  have hv := (selected_frame hs hu).2
  have hn : 0 ≤ mass (outside D U) := sum_nonneg (fun _ _ => sq_nonneg' _)
  have hv' : ‖g D U‖^2 ≤ m^2 := by linarith
  have ha := PCT.Winkel.amgm univ x (by rw [card_univ,row_count,← hk];omega)
    (fun i _ => (hp i).le) hx
  rw [card_univ,row_count,← hk,Nat.cast_add,Nat.cast_ofNat] at ha
  have hm := hs.pos
  rw [mul_pow,div_pow,hg',div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < m^2)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hv' (sq_nonneg _) (by positivity)) (sq_nonneg _)

theorem scalar_link (hk : k+2 = 2*r) (hs : Selected D r m) (hF : mass F = 1)
    {s d : ℝ} (he : s = base k / m * ‖g D F‖) (hpos : 0 < s)
    (hd : d^2 + s^2*((k:ℝ)+2)^2 ≤ (base k/m)^2 * mass (cof D F)) : Data k s d := by
  have hm := hs.pos
  have hg : g D F ≠ 0 := by intro h; simp [he,h] at hpos
  obtain ⟨x,U,hu,hp,hx,hg',hc⟩ := reduce_frame hF hg
  have hgU : 0 < ‖g D U‖^2 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (prod_nonneg (s:=univ) (fun i _ => (hp i).le)) h
    exact (pow_pos (norm_pos_iff.mpr hg) 2).not_ge (hg'.trans_le this)
  obtain ⟨hi,hb⟩ := selected_frame hs hu
  let e : Fin (k+2) ≃ Rows r := Fintype.equivOfCardEq (by rw [row_count,Fintype.card_fin,hk])
  let a (i) := sq (cof D U i) / m^2
  let z := ‖g D U‖^2 / m^2
  have hz : 0 < z := div_pos hgU (sq_pos_of_pos hm)
  have hn : 0 ≤ mass (outside D U) := sum_nonneg (fun _ _ => sq_nonneg' _)
  have hz' : z ≤ 1 := (div_le_one (by positivity : 0 < m^2)).mpr (by linarith)
  have hs2 : s^2 = (base k)^2 * z * ∏ i, x i := by
    rw [he,mul_pow,div_pow,hg'];unfold z;ring
  refine from_rows (fun i => x (e i)) (fun i => a (e i))
    ⟨fun i => (hp _).le,(Equiv.sum_comp e x).trans hx⟩ (fun _ => hp _)
    hz hz' ?_ ?_ ?_ ?_ ?_
  · intro i
    apply div_le_div_of_nonneg_right _ (sq_nonneg m)
    rw [frame_split D hu]; exact le_add_of_nonneg_right (sq_nonneg' _)
  · intro i; exact (div_le_one (by positivity : 0 < m^2)).mpr (hi _)
  · rw [Equiv.sum_comp e a,hk]
    unfold a z
    rw [← sum_div,div_le_iff₀ (by positivity : 0 < m^2)]
    change mass (cof D U) ≤ _
    rw [frame_sum D hu]
    field_simp
    linarith only [hb]
  · rw [Equiv.prod_comp e x,hs2,← base_sq]; have := base_pos k; field_simp
  · rw [Equiv.sum_comp e (fun i => a i * (1/x i))]
    apply (mul_le_mul_of_nonneg_left hd hz.le).trans
    rw [hc,hs2]
    have ha : ∑ i, a i * (1/x i) = (∑ i, sq (cof D U i) * (1/x i)) / m^2 := by
      rw [sum_div];apply sum_congr rfl;intro i _;unfold a;ring
    rw [ha,div_pow]
    exact le_of_eq (by ring)
end
end FullPf
