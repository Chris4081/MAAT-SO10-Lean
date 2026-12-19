import MAATSO10.HeavyGround
/-! Identical static light jets do not imply identical heavy response. -/
noncomputable section
namespace MAAT.Heavy
variable {v a b l M g k r : ℝ}

theorem reduced_jet (hM : 0 < M) (hk : 0 ≤ k) {x : Four} (hx : Orbit v x) :
    SameJet 3 (reduced v a b l M g k) (V v a b l) x := by
  intro n hn
  let c := fun z : Four => k*g^2/(8*(M^2+k*N z))
  let p := fun z : Four => C z * C z
  have hc : ContDiff ℝ n c :=
    contDiff_const.div (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (smoothN n))))
      (fun z => (mul_pos (by norm_num : (0:ℝ) < 8) (denom hM hk z)).ne')
  have hp : ContDiff ℝ n p := (smoothC n).mul (smoothC n)
  have hz : iteratedFDeriv ℝ n (fun z => c z * p z) x = 0 := by
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_mul_le hc hp x le_rfl).trans ?_
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    have hi : iteratedFDeriv ℝ (n-i) p x = 0 :=
      square_vanishes smoothC (on_orbit hx).2.1 (orbit_dc hx) _ (by omega)
    simp [hi]
  have e : reduced v a b l M g k = V v a b l + (fun z => c z * p z) := by
    funext z; simp only [reduced,Pi.add_apply,p,c,pow_two]
  rw [e,iteratedFDeriv_add_apply (g := fun z => c z * p z)
    (smoothV v a b l n).contDiffAt (hc.mul hp).contDiffAt,hz,add_zero]

/-- At fixed light field the heavy direction already detects a quadratic change. -/
theorem heavy_response {x : Four} (hx : Orbit v x) (t : ℝ) :
    energy v a b l M g k (x,t • x) - energy v a b l M g r (x,t • x) =
      (k-r)*v^4*t^2/2 := by
  rw [energy_orbit hx,energy_orbit hx,dot_right,dot_self,(on_orbit hx).1]
  ring

theorem same_symmetry_same_light_jet (h : Conditions v a b l) (hM : 0 < M) (hk : 0 < k) :
    ∃ G : ℝ, 0 < G ∧ ∀ g ≥ G, ∃ r : ℝ, 0 < r ∧ r < k ∧
      (∀ f, Symmetry (energy v a b l M g r) f ↔ Symmetry (energy v a b l M g k) f) ∧
      (∀ x, Orbit v x → SameJet 3 (reduced v a b l M g r) (reduced v a b l M g k) x) ∧
      (∃ z, energy v a b l M g r z < energy v a b l M g r (X₀ v,0)) ∧
      ExactPair v (energy v a b l M g k) := by
  obtain ⟨G,hG,hg⟩ := separation h hM hk
  refine ⟨G,hG,fun g h' => ?_⟩
  obtain ⟨r,hr,hrk,hs,hw,he⟩ := hg g h'
  refine ⟨r,hr,hrk,hs,?_,hw,he⟩
  intro x hx n hn
  exact (reduced_jet hM hr.le hx n hn).trans (reduced_jet hM hk.le hx n hn).symm

end MAAT.Heavy
