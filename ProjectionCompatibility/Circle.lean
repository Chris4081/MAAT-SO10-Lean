import ProjectionCompatibility.Sphere
namespace FullPf
open Matrix Real Set PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {X Y : Space K r M} {D : Matrix M M K} {m : ℝ}

structure Pair (X Y : Space K r M) : Prop where
  left : ‖X‖ = 1
  right : ‖Y‖ = 1
  orth : inner K X Y = 0

def arc (X Y : Space K r M) (t : ℝ) := cos t • X + sin t • Y
def speed (X Y : Space K r M) (t : ℝ) := (-sin t) • X + cos t • Y
def angle (X Y : Space K r M) := arccos ‖inner K X Y‖
def timeAt (k : ℕ) (s : ℝ) := arcsin (coord k s)

lemma unit_sq {E : Type*} [NormedAddCommGroup E] {x : E} (h : ‖x‖^2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]

lemma Pair.ip (h : Pair X Y) (a b c d : ℝ) :
    inner K (a • X + b • Y) (c • X + d • Y) = ((a*c+b*d:ℝ):K) := by
  have he : inner K Y X = 0 := by rw [← inner_conj_symm,h.orth,map_zero]
  simp only [inner_add_left,inner_add_right,RCLike.real_smul_eq_coe_smul (K:=K),
    inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K, h.orth,he,h.left,h.right]
  simp [RCLike.algebraMap_eq_ofReal,mul_comm]

lemma Pair.real_ip (h : Pair X Y) (a b c d : ℝ) :
    inner ℝ (a • X + b • Y) (c • X + d • Y) = a*c+b*d := by
  rw [ip_real,h.ip,RCLike.ofReal_re]

lemma Pair.unit (h : Pair X Y) (t : ℝ) : ‖arc X Y t‖ = 1 := by
  apply unit_sq
  rw [← real_inner_self_eq_norm_sq,arc,h.real_ip,← pow_two,← pow_two,add_comm,sin_sq_add_cos_sq]

lemma Pair.tangent (h : Pair X Y) (t : ℝ) :
    ‖speed X Y t‖ = 1 ∧ inner ℝ (arc X Y t) (speed X Y t) = 0 := by
  constructor
  · apply unit_sq
    rw [← real_inner_self_eq_norm_sq,speed,h.real_ip,← pow_two,← pow_two,neg_sq,sin_sq_add_cos_sq]
  · rw [arc,speed,h.real_ip];ring

lemma arc_diff (X Y : Space K r M) (t : ℝ) : HasDerivAt (arc X Y) (speed X Y t) t :=
  ((hasDerivAt_cos t).smul_const X).add ((hasDerivAt_sin t).smul_const Y)

lemma Pair.exact (h : Pair X Y) {a b : ℝ} (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2)) :
    angle (arc X Y a) (arc X Y b) = |a-b| := by
  have hh : a-b ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  rw [angle,arc,arc,h.ip,← cos_sub,RCLike.norm_ofReal,abs_of_nonneg (cos_nonneg_of_mem_Icc hh),
    ← cos_abs,arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith [hh.1,pi_pos],by linarith [hh.2,pi_pos]⟩)]

theorem arc_bound (hk : k+2 = 2*r) (hs : Selected D r m) (h : Pair X Y) {t : ℝ}
    (ht : 0 ≤ t) :
    |timeAt k (f k D m (arc X Y t)) - timeAt k (f k D m X)| ≤ t := by
  have hh := PCT.Profil.distance (k:=k) (f k D m ∘ arc X Y) ht
    ((f_cont k D m).comp (continuous_iff_continuousAt.mpr fun t => (arc_diff X Y t).continuousAt))
    (fun s => ⟨f_nonneg k D hs.pos _,f_bound hk hs (h.unit s)⟩)
  have he : arc X Y 0 = X := by simp [arc]
  suffices hh' : |timeAt k (f k D m (arc X Y t)) - timeAt k (f k D m (arc X Y 0))| ≤ t-0 by
    rwa [he,sub_zero] at hh'
  apply hh
  intro u _ hp _
  obtain ⟨hy,ht'⟩ := h.tangent u
  exact ⟨_,(f_diff hp).hasFDerivAt.comp_hasDerivAt u (arc_diff X Y u),
    sphere_data hk hs (h.unit u) hp (sgrad_bound _ hy ht')⟩
end
end FullPf
