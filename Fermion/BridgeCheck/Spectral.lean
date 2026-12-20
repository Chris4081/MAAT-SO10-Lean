import Mathlib.Tactic
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 4000000
structure Frame3 where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  unit : x^2+y^2+z^2=3
structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
def sq (u : Row) := u.a^2+u.b^2+u.c^2
def mean (u : Row) := (u.a+u.b+u.c)/3
def prod (u v : Row) := u.a*v.a+u.b*v.b+u.c*v.c
def triple (u v : Row) := 2*(u.a*v.b*v.c+u.b*v.a*v.c+u.c*v.a*v.b)
def shift (u : Row) (q : ℝ) : Row := ⟨u.a-q,u.b-q,u.c-q⟩
def center (u : Row) := shift u (mean u)
def vec (l : Frame3) : Row := ⟨l.x,l.y,l.z⟩
def angle (l : Frame3) := 1-mean (vec l)
def W (l : Frame3) := angle l*(2-angle l)
def axis (r : Row) := 3*(mean r)^2
def plus (l : Frame3) (r : Row) := 3*sq r-triple (vec l) r-(prod (vec l) r)^2/3
def minus (l : Frame3) (r : Row) := 3*sq r+triple (vec l) r-(prod (vec l) r)^2/3

lemma sqpos (v : Row) : 0 ≤ sq v := by unfold sq; positivity
lemma centered (v : Row) : sq v=axis v+sq (center v) := by
  simp only [axis,sq,center,shift,mean]; ring
lemma shape (l : Frame3) : 0 ≤ angle l ∧ angle l ≤ 0.43 ∧
    0 ≤ W l ∧ W l ≤ 0.68 ∧ sq (center (vec l))=3*W l := by
  have sm : 0 ≤ l.x+l.y+l.z := by linarith only [l.hx,l.hy,l.hz]
  have low : 1.71 ≤ l.x+l.y+l.z := by
    by_contra! h
    linarith only [l.unit,pow_le_pow_left₀ sm h.le 2,mul_nonneg l.hx l.hy,
      mul_nonneg l.hy l.hz,mul_nonneg l.hx l.hz]
  have hi : l.x+l.y+l.z ≤ 3 := by
    by_contra! h
    linarith only [l.unit,h,sq_nonneg (l.x+l.y+l.z-3),
      sq_nonneg (l.x-l.y),sq_nonneg (l.y-l.z),sq_nonneg (l.x-l.z)]
  have t : 0 ≤ angle l ∧ angle l ≤ 0.43 := by
    simp only [angle,vec,mean]; constructor <;> linarith
  refine ⟨t.1,t.2,mul_nonneg t.1 (by linarith only [t.2]),?_,?_⟩
  · unfold W; linarith only [t.2,sq_nonneg (angle l-0.43)]
  · have c := centered (vec l)
    rw [show sq (vec l)=3 from l.unit] at c
    unfold W angle axis at *
    linarith only [c]

lemma dot_bound (a b : Row) : (prod a b)^2 ≤ sq a*sq b := by
  unfold prod sq
  linarith only [sq_nonneg (a.a*b.b-a.b*b.a),sq_nonneg (a.a*b.c-a.c*b.a),
    sq_nonneg (a.b*b.c-a.c*b.b)]

lemma tri_bound (l : Frame3) (v : Row) {k : ℝ} (hk : 0 ≤ k) (p : 4*W l ≤ k^2) :
    |triple (center (vec l)) v| ≤ k*sq v := by
  let r : Row := ⟨v.b*v.c,v.a*v.c,v.a*v.b⟩
  have b : 3*sq r ≤ (sq v)^2 := by
    simp only [r,sq]
    linarith only [sq_nonneg (v.a^2-v.b^2),sq_nonneg (v.a^2-v.c^2),
      sq_nonneg (v.b^2-v.c^2)]
  have h := dot_bound (center (vec l)) r
  rw [(shape l).2.2.2.2] at h
  have eq : triple (center (vec l)) v = 2*prod (center (vec l)) r := by
    simp only [triple,prod,r]; ring
  apply le_of_sq_le_sq _ (mul_nonneg hk (sqpos _))
  rw [sq_abs,eq]
  linarith only [h,mul_le_mul_of_nonneg_left b (shape l).2.2.1,
    mul_le_mul_of_nonneg_right p (sq_nonneg (sq v))]

lemma expandP (l : Frame3) (r : Row) :
    let a := mean r
    let x := center (vec l)
    let v := center r
    let t := angle l
    plus l r = t*(4-t)*axis r+(4-t)*sq v-triple x v-
      (prod x v)^2/3+2*t*a*prod x v := by
  simp only [plus,axis,center,shift,mean,angle,prod,sq,triple,vec];ring

lemma expandM (l : Frame3) (r : Row) :
    let a := mean r
    let x := center (vec l)
    let v := center r
    let t := angle l
    minus l r = (4-t^2)*axis r+(2+t)*sq v+triple x v-
      (prod x v)^2/3-2*(2-t)*a*prod x v := by
  simp only [minus,axis,center,shift,mean,angle,prod,sq,triple,vec];ring

lemma neg_coarse (l : Frame3) (r : Row) : 0.25*sq r ≤ minus l r := by
  let k : ℝ := 7/4
  let q := k^2-l.z^2
  have qpos : 0 < q := by unfold q k; linarith only [l.unit,sq_nonneg l.x,sq_nonneg l.y]
  have D : 0 ≤ k^3-k*(l.x^2+l.y^2+l.z^2)+2*l.x*l.y*l.z := by
    rw [l.unit];unfold k;linarith only [mul_nonneg (mul_nonneg l.hx l.hy) l.hz]
  have e : 0 ≤ k*sq r + triple (vec l) r := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < k*q from mul_pos (by unfold k;norm_num) qpos)
    simp only [q,triple,vec,sq]
    linarith only [mul_nonneg qpos.le (sq_nonneg (k*r.a+l.z*r.b+l.y*r.c)),
      sq_nonneg (q*r.b+(k*l.x-l.z*l.y)*r.c),
      mul_nonneg (show 0 ≤ k by unfold k;norm_num) (mul_nonneg D (sq_nonneg r.c)),
      show q*(k*r.a+l.z*r.b+l.y*r.c)^2 = (k^2-l.z^2)*(k*r.a+l.z*r.b+l.y*r.c)^2 from rfl,
      show (q*r.b+(k*l.x-l.z*l.y)*r.c)^2 =
       ((k^2-l.z^2)*r.b+(k*l.x-l.z*l.y)*r.c)^2 from rfl]
  have p := dot_bound (vec l) r
  rw [show sq (vec l)=3 from l.unit] at p
  unfold minus
  unfold k at e
  linarith only [p,e]
end MAAT.Bridge
