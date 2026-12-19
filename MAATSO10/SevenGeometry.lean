import MAATSO10.SevenProjection

/-! z is fixed by the field and the chosen global nearest point.
Only its sign is adjusted when the cubic invariant is negative. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 1600000

def oriented (c y : ℝ) : ℝ := if c < 0 then -y else y
def normalZ (X x : Four) := oriented (C X) (proj (X-dot X x • x) x)

def seventhBound (p c r q z : ℝ) : Prop :=
  77*((|c|-3*r*z)^2+q*z^2) ≤ 680*q*(p-20/3*r^2*q-4/3*r^2*z)

structure Seven (n p c r d z : ℝ) : Prop extends Six n p c r d where
  z_bound : |z| ≤ d^2
  seventh : seventhBound p c r (d^2) z

theorem residual_seven {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    let X := r • unitBlade+Z
    let z := oriented (C X) (proj Z unitBlade)
    |z| ≤ N Z ∧ seventhBound (P X) (C X) r (N Z) z := by
  let X := r • unitBlade+Z
  let z := oriented (C X) (proj Z unitBlade)
  let cZ := oriented (C X) (C Z)
  have e : C X = C Z + 3*r*proj Z unitBlade := by
    have hc := C_split Z r 1
    rw [one_smul,← proj_eq] at hc
    unfold X
    linarith only [hc]
  have es : |C X| = cZ + 3*r*z := by
    unfold cZ z oriented
    split
    · rw [abs_of_neg (by assumption)]
      linarith only [e]
    · rw [abs_of_nonneg (by linarith)]
      exact e
  have ez : |z| = |proj Z unitBlade| := by unfold z oriented; split <;> simp
  have hv : |z| ≤ s₂ Z := ez.trans_le (proj_bound Z)
  have hs : |z| ≤ N Z := by
    unfold s₂ at hv
    linarith only [hv,weight_bound ha]
  refine ⟨hs,?_⟩
  change seventhBound (P X) (C X) r (N Z) z
  rcases (nn Z).eq_or_lt with h|h
  · have z0 : z = 0 := abs_nonpos_iff.mp (hs.trans h.ge)
    have cz : C Z = 0 := by rw [n_eq_zero h.symm,c0]
    have cc : cZ = 0 := by simp [cZ,cz,oriented]
    simp [seventhBound,es,cc,z0,← h]
  have hd : dot unitBlade Z = 0 := by simp [dot,unit_single,Pi.single_apply,hz]
  have hb : cZ^2+N Z*z^2 ≤ 4*N Z*N (U Z) := by
    have hh := two_projections Z unitBlade unit_data.1 hd
    unfold cZ z oriented
    split <;> simpa only [neg_sq] using hh
  exact Seventh.seventh _ _ r _ _ z _ cZ _ _ _ _ _ _ h (single_mass ha)
    (mass_split Z) ((le_abs_self z).trans hv) (sector_D ha hz r) (wedge_three_quarters Z)
    (young_wedge ha hz r) (exterior_identity X) (projected_gradient Z) es hb

theorem seven_frame {Y : Four} (hy : Nearest 1 Y (X₀ 1)) :
    ∃ d, Seven (N Y) (P Y) (C Y) (Y first) d (normalZ Y (X₀ 1)) := by
  obtain ⟨d,s⟩ := six_frame hy
  let r := Y first
  let Z := Y-r • unitBlade
  have hz : Z first = 0 := by simp [Z,r,unit_single]
  have sum : r • unitBlade+Z = Y := by unfold Z; abel
  have hs := N_split hz r 1
  rw [one_smul,sum,one_pow,one_mul] at hs
  have eq : N Z = d^2 := by unfold r at hs; linarith only [hs,s.split]
  have h := residual_seven (Z := Z) (normal hy) hz r
  dsimp only at h
  rw [sum,eq] at h
  have ev : normalZ Y (X₀ 1) = oriented (C Y) (proj Z unitBlade) := by
    rw [normalZ,X₀,one_smul,show dot Y unitBlade = Y first by simp [dot,unit_single,Pi.single_apply]]
  rw [ev]
  exact ⟨d,s,h.1,h.2⟩

theorem seven_nearest {X x : Four} (hx : Nearest 1 X x) :
    ∃ d, Seven (N X) (P X) (C X) (dot X x) d (normalZ X x) := by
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
  rw [← hz,hh,← oN g hg X,← oP g hg X,← oC g hg X]
  exact seven_frame hc

theorem seven_geometry (X : Four) :
    ∃ x d, Nearest 1 X x ∧ Seven (N X) (P X) (C X) (dot X x) d (normalZ X x) := by
  obtain ⟨x,hx⟩ := nearest_exists (by norm_num : (0:ℝ)<1) X
  obtain ⟨d,h⟩ := seven_nearest hx
  exact ⟨x,d,hx,h⟩

theorem excludes_first {X x : Four} (hx : Nearest 1 X x) (hn : N X = 1)
    (hr : dot X x = 3/5) (hp : P X = 2) (hc : |C X| = 2) : False := by
  obtain ⟨d,h⟩ := seven_nearest hx
  have hq : d^2 = 16/25 := by
    have hs := h.split
    rw [hr] at hs
    linarith only [hn,hs]
  have hy := h.seventh
  rw [seventhBound,hp,hc,hr,hq] at hy
  exact Seventh.exclude _ hy

end MAAT.Cone
