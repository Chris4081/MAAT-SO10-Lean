import ProjectionCompatibility.Extreme

/-! k = n - 2. Level s = p/(L times product of the r largest pair values). -/
namespace PCT.Profil
open Set Real Finset
noncomputable section
def tip (k : ℕ) : ℝ := 1/((k:ℝ)+2)
def psi (k : ℕ) (u : ℝ) := u*(1-u)^(k+1)
def rate (k : ℕ) (u : ℝ) := (1-u)^k*(1-((k:ℝ)+2)*u)^2
def slope (k : ℕ) (u : ℝ) := (1-u)^k*(1-((k:ℝ)+2)*u)
def Data (k : ℕ) (s d : ℝ) : Prop :=
  ∃ x : Fin (k+2) → ℝ, x ∈ fiber (k+2) (s^2/((k:ℝ)+1)^(k+1)) ∧
    d^2 ≤ s^2*(recip x-((k:ℝ)+2)^2)

lemma tip_bounds (k : ℕ) : 0 < tip k ∧ tip k < 1 := by
  unfold tip
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) k)])

lemma psi_deriv (k : ℕ) (u : ℝ) : HasDerivAt (psi k) (slope k u) u := by
  have hh := (hasDerivAt_id' u).mul (((hasDerivAt_id' u).const_sub 1).pow (k+1))
  convert hh using 1
  unfold slope
  simp [pow_succ]
  ring

lemma slope_pos {k : ℕ} {u : ℝ} (hu : u < tip k) : 0 < slope k u := by
  have h1 := sub_pos.mpr (hu.trans (tip_bounds k).2)
  have he : 0 < 1-((k:ℝ)+2)*u := by
    unfold tip at hu
    rw [lt_div_iff₀ (by positivity)] at hu
    linarith
  exact mul_pos (pow_pos h1 _) he

theorem psi_mono (k : ℕ) : StrictMonoOn (psi k) (Icc 0 (tip k)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold psi; fun_prop)
  rw [interior_Icc]
  intro u hu
  rw [(psi_deriv k u).deriv]
  exact slope_pos hu.2

theorem root_unique (k : ℕ) {y : ℝ} (hy : y ∈ Icc 0 (psi k (tip k))) :
    ∃! u, u ∈ Icc 0 (tip k) ∧ psi k u = y := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (tip_bounds k).1.le
    (show ContinuousOn (psi k) (Icc 0 (tip k)) by unfold psi; fun_prop)
    (show y ∈ Icc (psi k 0) (psi k (tip k)) by simpa [psi] using hy)
  exact ⟨x,⟨hx,he⟩,fun _ hz => (psi_mono k).injOn hz.1 hx (hz.2.trans he.symm)⟩

lemma scalar_identity (k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u+((k:ℝ)+1)*v=1) :
    psi k u * (1/u+((k:ℝ)+1)/v-((k:ℝ)+2)^2) = rate k u := by
  have he : 1-u = ((k:ℝ)+1)*v := by linarith
  unfold psi rate
  rw [pow_succ]
  have h1 : u*(1-u)*(1/u+((k:ℝ)+1)/v-((k:ℝ)+2)^2) = (1-((k:ℝ)+2)*u)^2 := by
    have hh : ((k:ℝ)+1)/v=((k:ℝ)+1)^2/(1-u) := by rw [he]; field_simp
    rw [hh]
    have hne : 0 < 1-u := by rw [he]; positivity
    field_simp
    ring
  linear_combination (1-u)^k * h1

theorem profile {k : ℕ} {s d u : ℝ} (hs : 0 < s) (h : Data k s d)
    (hu : u ∈ Icc 0 (tip k)) (he : psi k u = s^2) :
    d^2 ≤ rate k u := by
  obtain ⟨x,hx,hd⟩ := h
  obtain ⟨a,b,ha,hab,hsum,hp,hr⟩ := extreme (by omega : 2 ≤ k+2) (by positivity) hx
  simp only [show k+2-1=k+1 by omega, Nat.cast_add,Nat.cast_one] at hsum hp hr
  have ht : a ∈ Icc 0 (tip k) := by
    refine ⟨ha.le,?_⟩
    unfold tip
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hsum,mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (k:ℝ)+1)]
  have he' : psi k a = s^2 := by
    unfold psi
    rw [show 1-a=((k:ℝ)+1)*b by linarith,mul_pow,mul_left_comm, hp]
    field_simp
  have hEq := (psi_mono k).injOn ht hu (he'.trans he.symm)
  subst a
  apply hd.trans
  rw [← scalar_identity k ha (ha.trans_le hab) hsum,he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) (sq_nonneg _)
end
end PCT.Profil
