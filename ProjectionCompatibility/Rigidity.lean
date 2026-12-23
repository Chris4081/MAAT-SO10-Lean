import ProjectionCompatibility.Exact
namespace FullPf
open Matrix Finset Real PCT.Profil Set
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k n : ℕ} {s d : ℝ}

theorem scalar_ceiling (hs : 0 < s) (hv : Valid k s)
    {x : Fin (k+2) → ℝ} (hx : x ∈ fiber (k+2) (s^2/((k:ℝ)+1)^(k+1))) :
    s^2*(recip x-((k:ℝ)+2)^2) ≤ rate k (branch k (s^2)) := by
  obtain ⟨hb,he⟩ := branch_valid ⟨sq_nonneg _,hv.2⟩
  rcases le_total (s^2*(recip x-((k:ℝ)+2)^2)) 0 with h|h
  · have hn := sub_nonneg.mpr (hb.2.trans (tip_bounds k).2.le)
    exact h.trans (mul_nonneg (pow_nonneg hn _) (sq_nonneg _))
  have hi := Real.sq_sqrt h
  exact hi.ge.trans (profile hs ⟨x,hx,hi.le⟩ hb he)

theorem extremal_virtual (hs : 0 < s) (hv : Valid k s) (he : d^2 = rate k (branch k (s^2)))
    {x : Fin (k+2) → ℝ} (hx : x ∈ fiber (k+2) (s^2/((k:ℝ)+1)^(k+1)))
    (hd : d^2 ≤ s^2*(recip x-((k:ℝ)+2)^2)) :
    ∃ i j, x i ≤ x j ∧ ∀ l, l ≠ i → x l = x j := by
  apply shape (by omega) (by positivity) hx
  intro y hy
  have hh := scalar_ceiling hs hv hy
  rw [he] at hd
  exact (sub_le_sub_iff_right _).mp ((mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp (hh.trans hd))

theorem virtual_shape_at_maximum {D : Matrix M M K} {X : Space K r M} {m : ℝ}
    (hk : k+2 = 2*r) (hm : Selected D r m) (hx : ‖X‖ = 1) (hp : 0 < f k D m X)
    (he : ‖sgrad (f k D m) X‖^2 = rate k (branch k ((f k D m X)^2))) :
    ∃ x ∈ fiber (k+2) ((f k D m X)^2/((k:ℝ)+1)^(k+1)),
      ‖sgrad (f k D m) X‖^2 = (f k D m X)^2*(recip x-((k:ℝ)+2)^2) ∧
      ∃ i j, x i ≤ x j ∧ ∀ l, l ≠ i → x l = x j := by
  have hv : Valid k (f k D m X) := ⟨hp.le,f_bound hk hm hx⟩
  obtain ⟨x,hx',hd⟩ := sphere_data hk hm hx hp (abs_of_nonneg (norm_nonneg _)).le
  exact ⟨x,hx',le_antisymm hd ((scalar_ceiling hp hv hx').trans_eq he.symm),
    extremal_virtual hp hv he hx' hd⟩

/-- Equality certificate and exact deficit before splitting the two masses. -/
theorem budget_gap (a b : Fin n → ℝ) (z : ℝ) (i j : Fin n) (hij : i ≠ j) (v : ℝ) :
    z*(∑ l, b l) + (1-z)*(b i+b j) - ∑ l, a l*b l =
    v*(2+((n:ℝ)-2)*z-∑ l, a l) +
    (1-a i)*(b i-v) + (1-a j)*(b j-v) +
    ∑ l ∈ (univ.erase i).erase j, (a l-z)*(v-b l) := by
  let c (l) := (a l-z)*(v-b l)
  have he : ∑ l ∈ (univ.erase i).erase j, c l = (∑ l, c l)-c i-c j := by
    linarith only [sum_erase_add univ c (mem_univ i),
      sum_erase_add (univ.erase i) c (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  unfold c at he
  rw [he]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem near_geodesic {D : Matrix M M K} {X Y Z : Space K r M} {m ε : ℝ}
    (hk : k+2 = 2*r) (hm : Selected D r m)
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (he : angle X Z + angle Z Y ≤ timeAt k (f k D m Y) - timeAt k (f k D m X) + ε) :
    0 ≤ angle X Z - (timeAt k (f k D m Z) - timeAt k (f k D m X)) ∧
    angle X Z - (timeAt k (f k D m Z) - timeAt k (f k D m X)) ≤ ε := by
  have h1 := (abs_le.mp (distance_lower hk hm hx hz)).1
  have h2 := (abs_le.mp (distance_lower hk hm hz hy)).1
  constructor <;> linarith
end
end FullPf
