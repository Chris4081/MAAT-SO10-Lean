import MAATSO10.NinthAxes

/-! Normal-frame estimates and transport to the common global maximum. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 2600000

structure NinthData (n p r z D W : ℝ) : Prop where
  axes : ∃ t w, AxisData n (r^2) D W t ∧ AxisProfile n W t w
  identity : p = 2*D-W
  pos : 0 ≤ W
  sharp : 4*W ≤ 3*D
  young : W ≤ 15/16*D + r^2*(25/2*(n-r^2) - 65/4*|z|)
  defect : W ≤ 7*(p-8*r^2*(n-r^2))

theorem ninth_normal {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    let Y := r • unitBlade+Z
    wedgeSq Y ≤ 15/16*D Y + r^2*(25/2*N Z - 65/4*|proj Z unitBlade|) ∧
    wedgeSq Y ≤ 7*(P Y-8*r^2*N Z) := by
  obtain ⟨k,hk⟩ := P_split hz
  have h (t : ℝ) :
      wedgeSq (t • unitBlade+Z) = 4*t^2*s₀ Z-t*k+wedgeSq Z := by
    have e := hk t 1
    rw [one_smul,exterior_identity,D_split ha hz,exterior_identity,quartCurv] at e
    unfold s₀ s₁ s₂
    linarith only [e]
  have h1 := exterior_nonneg ((-4*r) • unitBlade+Z)
  have h2 := exterior_nonneg ((-3*r/4) • unitBlade+Z)
  rw [h] at h1 h2
  dsimp only
  rw [exterior_identity,sector_D ha hz,h,mass_split]
  have b := mul_le_mul_of_nonneg_left (proj_bound Z) (sq_nonneg r)
  have u := mul_nonneg (sq_nonneg r) (single_mass ha)
  constructor <;> linarith only [h1,h2,b,u,wedge_three_quarters Z]

theorem ninth_frame {Y : Four} (hy : Nearest 1 Y (X₀ 1)) :
    NinthData (N Y) (P Y) (Y first) (normalZ Y (X₀ 1)) (D Y) (wedgeSq Y) := by
  let r := Y first
  let Z := Y-r • unitBlade
  have hz : Z first = 0 := by simp [Z,r,unit_single]
  have sum : r • unitBlade+Z = Y := by unfold Z; abel
  have hs := N_split hz r 1
  rw [one_smul,sum,one_pow,one_mul] at hs
  have hq : N Y-r^2 = N Z := by linarith only [hs]
  have he := ninth_normal (Z := Z) (normal hy) hz r
  dsimp only at he
  rw [sum,← hq] at he
  have ev : |normalZ Y (X₀ 1)| = |proj Z unitBlade| := by
    rw [normalZ,X₀,one_smul,show dot Y unitBlade = Y first by simp [dot,unit_single,Pi.single_apply]]
    unfold oriented
    split <;> simp [Z,r]
  exact ⟨axes_frame hy,exterior_identity Y,exterior_nonneg Y,wedge_three_quarters Y,
    by rw [ev]; exact he.1,he.2⟩

theorem ninth_nearest {X x : Four} (hx : Nearest 1 X x) :
    NinthData (N X) (P X) (dot X x) (normalZ X x) (D X) (wedgeSq X) := by
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  have hh : dot X x = changeAxes g X first := by
    unfold dot
    rw [← change_dot g hg X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  have hz : normalZ (changeAxes g X) (X₀ 1) = normalZ X x := by
    rw [← he,normalZ,normalZ,oC _ hg,
      show dot (changeAxes g X) (changeAxes g x) = dot X x from change_dot g hg X x,
      ← change_scale,← change_sub,proj_invariant hg]
  rw [← hz,hh,← oN g hg X,← oP g hg X,← oD g hg X,← (change_data g hg X).2.2]
  exact ninth_frame hc

theorem nine_geometry (X : Four) :
    ∃ x d, Nearest 1 X x ∧ Seven (N X) (P X) (C X) (dot X x) d (normalZ X x) ∧
      eighthBound (N X) (P X) (dot X x) ∧
      NinthData (N X) (P X) (dot X x) (normalZ X x) (D X) (wedgeSq X) := by
  obtain ⟨x,d,hx,h7,h8⟩ := eight_geometry X
  exact ⟨x,d,hx,h7,h8,ninth_nearest hx⟩

theorem ninth_scalar {p z D W : ℝ} (h : NinthData 1 p (9/20) z D W)
    (hz : 3/4 ≤ |z|) : 2.104 < p := by
  obtain ⟨t,_,s,_⟩ := h.axes
  have m (i j : Axis) (hij : i ≤ j) : t j ≤ t i := s.ord hij
  apply Ninth.stronger (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) D W p
    ⟨m 0 1 (by decide),m 1 2 (by decide),m 2 3 (by decide),m 3 4 (by decide),
      m 4 5 (by decide),m 5 6 (by decide),m 6 7 (by decide),m 7 8 (by decide),
      m 8 9 (by decide),s.lo⟩ (by linarith only [s.total]) (by linarith only [s.pur])
    (by linarith only [s.first3]) (by linarith only [s.first5])
    (by linarith only [s.cap,sq_nonneg (1-t 0)]) _ _ h.pos h.identity
    (by linarith only [h.young,hz])
  · apply Ninth.six _ _ (t 6) (t 7) (t 8) (t 9) _ s.six
    linarith only [s.total]
  · apply Ninth.seven _ _ (t 7) (t 8) (t 9) _ s.seven
    linarith only [s.total]

theorem ninth_bound {X x : Four} (hx : Nearest 1 X x) (hn : N X = 1)
    (hr : dot X x = 9/20) (hz : 3/4 ≤ |normalZ X x|) : 2.104 < P X := by
  have h := ninth_nearest hx
  rw [hn,hr] at h
  exact ninth_scalar h hz

theorem ninth_energy {X x : Four} (hx : Nearest 1 X x) (hn : N X = 1)
    (hr : dot X x = 9/20) (hz : 3/4 ≤ |normalZ X x|) (hc : |C X| = 2) :
    0.00006621 < Vhat 1 0.08355109347883612 0.14786264428575807 3 0.03 X := by
  have hh := Ninth.energy _ (ninth_bound hx hn hr hz)
  have hs : (C X)^2 = 2^2 := by rw [← sq_abs,hc]
  simp only [Vhat,V,hn,one_pow,mul_one,div_one,hs]
  linarith only [hh,neg_le_abs (C X),hc]

end MAAT.Cone
