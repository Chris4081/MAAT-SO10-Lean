import BridgeCheck.Gap
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000
/- The real and imaginary parts are in the real structure defined by the
   inner complementary pairing. For the other twelve complex coordinates
   per inner two-form, group the signed complementary entries in pairs. -/
structure Slice where
  re : Row
  im : Row
  left : Fin 4 → Row
  right : Fin 4 → Row
abbrev Central := Fin 6 → Slice
def off (l : Frame3) (x y : Row) := 2*(l.x*x.a*y.a+l.y*x.b*y.b+l.z*x.c*y.c)
def size (s : Slice) := sq s.re+sq s.im+∑ j, (sq (s.left j)+sq (s.right j))
def coupling (l : Frame3) (s : Slice) :=
  triple (vec l) s.re-triple (vec l) s.im+∑ j, off l (s.left j) (s.right j)
def line (l : Frame3) (s : Slice) :=
  ((prod (vec l) s.re)^2+(prod (vec l) s.im)^2)/3
def mass (c : Central) := ∑ i, size (c i)
def retained (c : Central) := ∑ i, axis (c i).re
def totalQ (l : Frame3) (c : Central) := ∑ i, coupling l (c i)
def totalLine (l : Frame3) (c : Central) := ∑ i, line l (c i)
def loss (l : Frame3) (c : Central) := 3*mass c-totalQ l c-totalLine l c

lemma off_cost (l : Frame3) (x y : Row) {k : ℝ} (a : l.x ≤ k) (b : l.y ≤ k) (c : l.z ≤ k) :
    off l x y ≤ k*(sq x+sq y) := by
  have t (r u v : ℝ) (hr : 0 ≤ r) (s : r ≤ k) : 2*r*u*v ≤ k*(u^2+v^2) := by
    linarith only [mul_nonneg hr (sq_nonneg (u-v)),mul_le_mul_of_nonneg_right s
      (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  unfold off sq
  linarith only [t _ x.a y.a l.hx a,t _ x.b y.b l.hy b,t _ x.c y.c l.hz c]

lemma basic (l : Frame3) : l.x ≤ 1.75 ∧ l.y ≤ 1.75 ∧ l.z ≤ 1.75 := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [l.unit,sq_nonneg l.x,sq_nonneg l.y,sq_nonneg l.z,
    sq_nonneg (l.x-1.75),sq_nonneg (l.y-1.75),sq_nonneg (l.z-1.75)]

lemma near_axes (l : Frame3) (h : angle l ≤ 0.014) :
    l.x ≤ 1.44 ∧ l.y ≤ 1.44 ∧ l.z ≤ 1.44 := by
  have t : 0 ≤ angle l := (shape l).1
  have e := (shape l).2.2.2.2
  have b : sq (center (vec l)) ≤ 0.084 := by
    rw [e,W];linarith only [h,sq_nonneg (angle l)]
  simp only [sq,center,shift,vec] at b
  let m := mean (vec l)
  change (l.x-m)^2+(l.y-m)^2+(l.z-m)^2 ≤ 0.084 at b
  have n : m ≤ 1 := by unfold angle at t;linarith
  refine ⟨?_,?_,?_⟩ <;> linarith only [b,n,sq_nonneg (l.x-m),sq_nonneg (l.y-m),sq_nonneg (l.z-m),
    sq_nonneg (l.x-m-0.44),sq_nonneg (l.y-m-0.44),sq_nonneg (l.z-m-0.44)]

lemma maxtri (l : Frame3) (v : Row) : |triple (vec l) v| ≤ 2*sq v := by
  let r : Row := ⟨v.b*v.c,v.a*v.c,v.a*v.b⟩
  have b : 3*sq r ≤ (sq v)^2 := by
    simp only [r,sq]
    linarith only [sq_nonneg (v.a^2-v.b^2),sq_nonneg (v.a^2-v.c^2),sq_nonneg (v.b^2-v.c^2)]
  have h := dot_bound (vec l) r
  rw [show sq (vec l)=3 from l.unit] at h
  have eq : triple (vec l) v = 2*prod (vec l) r := by simp only [triple,prod,r]; ring
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sqpos _))
  rw [sq_abs,eq]
  linarith only [h,b]

lemma off_sum (l : Frame3) (s : Slice) {k : ℝ} (q : l.x ≤ k ∧ l.y ≤ k ∧ l.z ≤ k) :
    (∑ j, off l (s.left j) (s.right j)) ≤ k*∑ j, (sq (s.left j)+sq (s.right j)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => off_cost l _ _ q.1 q.2.1 q.2.2
lemma off_pos (s : Slice) : 0 ≤ ∑ j, (sq (s.left j)+sq (s.right j)) :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sqpos _) (sqpos _)

theorem signs (l : Frame3) (c : Central) :
    totalQ l c ≤ 2*mass c ∧ totalLine l c ≤ mass c ∧
    0 ≤ retained c ∧ retained c ≤ mass c := by
  unfold totalQ totalLine retained mass
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ => ?_,Finset.sum_le_sum fun i _ => ?_,
    Finset.sum_nonneg fun i _ => ?_,Finset.sum_le_sum fun i _ => ?_⟩
  · unfold coupling size
    linarith only [(abs_le.mp (maxtri l (c i).re)).2,(abs_le.mp (maxtri l (c i).im)).1,
      off_sum l (c i) (basic l),off_pos (c i)]
  · have t (r : Row) : (prod (vec l) r)^2 ≤ 3*sq r := by
      simpa only [show sq (vec l)=3 from l.unit] using dot_bound (vec l) r
    unfold line size
    linarith only [t (c i).re,t (c i).im,off_pos (c i)]
  · unfold axis;positivity
  · unfold size;linarith only [centered (c i).re,sqpos (center (c i).re),sqpos (c i).im,off_pos (c i)]

lemma assemble (l : Frame3) (c : Central) (a b k : ℝ)
    (q : l.x ≤ k ∧ l.y ≤ k ∧ l.z ≤ k) (r : k+b ≤ 3)
    (g : ∀ v, a*axis v + b*sq (center v) ≤ plus l v ∧ b*sq v ≤ minus l v) :
    a*retained c+b*(mass c-retained c) ≤ loss l c := by
  unfold loss retained mass totalQ totalLine
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have f := (g (c i).re).1
  have m := (g (c i).im).2
  unfold plus at f
  unfold minus at m
  unfold size coupling line
  linarith only [f,m,off_sum l (c i) q,mul_le_mul_of_nonneg_right r (off_pos (c i)),
      congrArg (fun z => b*z) (centered (c i).re)]

theorem joint (l : Frame3) (c : Central) :
    2.5*angle l*retained c+0.25*(mass c-retained c) ≤ loss l c ∧
    (angle l ≤ 0.03 → 3.47*angle l*retained c+1.22*(mass c-retained c) ≤ loss l c) ∧
    (angle l ≤ 0.014 → 3.486*angle l*retained c+1.56*(mass c-retained c) ≤ loss l c) := by
  exact ⟨assemble l c _ _ _ (basic l) (by norm_num) (fun v => ⟨pos_coarse l v,neg_coarse l v⟩),
    fun h => assemble l c _ _ _ (basic l) (by norm_num) (fun v => cloud_spectrum l v h),
    fun h => assemble l c _ _ _ (near_axes l h) (by norm_num) (fun v => sharp_spectrum l v h)⟩
end MAAT.Bridge
#print axioms MAAT.Bridge.signs
#print axioms MAAT.Bridge.joint
