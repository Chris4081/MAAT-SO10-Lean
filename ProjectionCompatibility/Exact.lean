import ProjectionCompatibility.Levels
namespace FullPf
open Matrix Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r : ℕ}
    {D : Matrix M M K} {q q' : ℝ}

def std (K : Type*) [RCLike K] (r : ℕ) : Matrix (Rows r) (Rows r) K :=
  blocks (fun _ => 1)
def maximum (D : Matrix M M K) (r : ℕ) (q : ℝ) : ℝ := sSup (gradSq D '' level D r q)

theorem std_selected (K : Type*) [RCLike K] (r : ℕ) : Selected (std K r) r 1 := by
  refine ⟨r,fun _ => 1,1,Finset.univ,1,⟨fun _ => one_pos,?_,?_,rfl⟩,
    by simp,⟨one_pos,by simp,by simp⟩,by simp⟩
  · intro i j
    change ((1 : Matrix (Rows r) (Rows r) K)ᴴ * (1 : Matrix (Rows r) (Rows r) K)) i j = _
    rw [conjTranspose_one,Matrix.one_mul,one_apply]
  · intro z hz i
    have hh : std K r * (std K r)ᴴ = 1 := by
      rw [std,block_sq];simp
    have he := congrArg (fun v => (std K r)ᴴ *ᵥ v) hz
    simp only [mulVec_mulVec,Matrix.mul_eq_one_comm.mp hh,one_mulVec,mulVec_zero] at he
    rw [he,zero_dotProduct]

theorem exact_range (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank) :
    (level D r q).Nonempty ↔ q ∈ Icc 0 (scale D r * P r) :=
  range_selected hr (scale_spec hD hr hd)

theorem exact_profile (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank)
    (hq : q ∈ Ioc 0 (scale D r * P r)) :
    IsGreatest (gradSq D '' level D r q) (G r (scale D r) q) :=
  maximum_selected hr (scale_spec hD hr hd) hq

theorem exact_scaling (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank)
    (hq : q ∈ Ioc 0 (scale D r * P r)) :
    maximum D r q = (scale D r)^2 * maximum (std K r) r (q / scale D r) := by
  have hm := (scale_spec hD hr hd).pos
  have hq' : q/scale D r ∈ Ioc 0 (1*P r) :=
    ⟨div_pos hq.1 hm,(div_le_iff₀ hm).mpr (by rw [one_mul,mul_comm];exact hq.2)⟩
  rw [maximum,maximum,(exact_profile hr hD hd hq).csSup_eq,
    (maximum_selected hr (std_selected K r) hq').csSup_eq,G,G,u,u,one_mul,div_div,mul_pow]
  ring

theorem exact_distance (hr : 0 < r) (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank)
    (hq : q ∈ Icc 0 (scale D r * P r)) (hq' : q' ∈ Icc 0 (scale D r * P r)) :
    IsLeast (distances D r q q') |T r (scale D r) q - T r (scale D r) q'| :=
  distance_selected hr (scale_spec hD hr hd) hq hq'

/-- One unconditional matrix statement. Every level is a set of actual matrices. -/
theorem full_profile (D : Matrix M M K) (r : ℕ) (hr : 0 < r)
    (hD : Dᵀ = -D) (hd : 2*r ≤ D.rank) :
    0 < scale D r ∧
    (∀ q, (∃ F : Matrix (Rows r) M K, mass F = 1 ∧ p D F = q) ↔ q ∈ Icc 0 (scale D r * P r)) ∧
    (∀ q ∈ Icc 0 (scale D r * P r), u r (scale D r) q ∈ Icc 0 (tip (idx r)) ∧
      ∀ x ∈ Icc 0 (tip (idx r)), q^2 = (scale D r)^2*(L r)^2*psi (idx r) x ↔ x = u r (scale D r) q) ∧
    (∀ F : Matrix (Rows r) M K, 0 < p D F → DifferentiableAt ℝ (pFun D) (pack F)) ∧
    (∀ q ∈ Ioc 0 (scale D r * P r), IsGreatest (gradSq D '' level D r q) (G r (scale D r) q) ∧
      maximum D r q = (scale D r)^2 * maximum (std K r) r (q / scale D r)) ∧
    (∀ q ∈ Icc 0 (scale D r * P r), ∀ q' ∈ Icc 0 (scale D r * P r),
      IsLeast (distances D r q q') |T r (scale D r) q - T r (scale D r) q'|) := by
  have hm := (scale_spec hD hr hd).pos
  exact ⟨hm,fun _ => exact_range hr hD hd,fun _ h => root_physical hr hm h,
    fun _ h => p_diff h,fun _ h => ⟨exact_profile hr hD hd h,exact_scaling hr hD hd h⟩,
    fun _ h _ h' => exact_distance hr hD hd h h'⟩
end
end FullPf
