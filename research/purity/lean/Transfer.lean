import Cells
import Level
import Near
import Defect
import Balance
noncomputable section
namespace VZero
set_option maxHeartbeats 8000000

-- q is the occupancy on the chosen, possibly non-natural, axis.
-- N is the squared norm left after the second projection, A,B the two complementary lists.
theorem arbitrary_axis (q N A B R : ℝ) (mass : N ≤ 1-q) (n : 0 ≤ N)
    (pair : R ≤ A*B) (aa : A=N) (bb : B=N) : R ≤ (1-q)^2 := by
  subst A B
  linarith only [pair,pow_le_pow_left₀ n mass 2]

-- Split the residual 9-dimensional four-form on the first axis.
-- x is the three-form mass, y the four-form mass; l is its occupation on the test direction.
theorem link (a j x y l R : ℝ) (xx : a-j ≤ x) (total : x+y=1-j)
    (pos : 0 ≤ l) (d : R ≤ 4*x*(y-l)+4*l*(y-l)) (cap : R ≤ (1-j)^2) :
    ∃ z : ℝ, a-j ≤ z ∧ R ≤ 4*z*(1-j-z) := by
  by_cases h : x ≤ y
  · exact ⟨(1-j)/2,by linarith,by linarith only [cap]⟩
  · refine ⟨x,xx,?_⟩
    rw [show 1-j-x=y by linarith]
    linarith only [d,mul_nonneg pos (sub_nonneg.mpr (le_of_not_ge h)),sq_nonneg l]

-- A scalar interface for both parity cases. The vector geometry is in the note.
def Split (W D b d c : ℝ) : Prop :=
  ∃ a e p f u H g Z Y : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ p ∧ 0 ≤ f ∧ 0 ≤ u ∧ 0 ≤ Y ∧
  a+b+c+d+e=1 ∧ 4*a+3*b+2*c+d=8/3-D ∧
  p^2=3*a*e ∧ f^2=3*b*d ∧ H^2=4/3*(c^2-u^2) ∧ Y^2+4*g^2=4*c*e ∧
  W ≤ 4/3*(p+u+f)^2+(Y+d)^2 ∧ Cost Z c e H g ∧
  ∃ t : ℝ, 0 ≤ t ∧ t^2=8/9*D-5/12*D^2 ∧ t^2-3*t*(b+d) ≤ Z ∧
    (b+d=0 → Z=t^2)

theorem toData (W D b d c : ℝ) (s : Split W D b d c) : Data W D b d c := by
  obtain ⟨a,e,p,f,u,H,g,Z,Y,ha,hb,hc,hd,he,hp,hf,hu,hY,n,deg,pp,ff,hh,yy,w,
    cost,t,ht,tt,dev,_⟩ := s
  have aa : a=2/3-D/4-3*b/4-d/4-c/2 := by linarith
  have ee : e=base D b d-c/2 := by unfold base; linarith
  have pr : 4*p ≤ 2*a+6*e := by
    by_contra! h
    linarith only [pp,sq_nonneg (a-3*e),mul_pos (sub_pos.mpr h) (show 0 < 4*p+(2*a+6*e) by linarith)]
  have fr : 4*f ≤ 2.78*b+4.34*d := by
    by_contra! h
    linarith only [ff,sq_nonneg (2.78*b-4.34*d),mul_nonneg hb hd,
      mul_pos (sub_pos.mpr h) (show 0 < 4*f+(2.78*b+4.34*d) by linarith)]
  have yc : Y ≤ 0.7075*(c+2*e) := by
    by_contra! h
    linarith only [yy,sq_nonneg g,sq_nonneg (c-2*e),sq_nonneg (c+2*e),
      mul_pos (sub_pos.mpr h) (show 0 < Y+0.7075*(c+2*e) by linarith)]
  refine ⟨p,f,u,H,g,Z,hb,hd,by linarith,hc,hp,hf,hu,?_,hh,?_,?_,?_,?_⟩
  · rw [← aa,← ee]; exact pp
  · unfold top
    linarith
  · have e0 : base D b d=c/2+e := by linarith only [ee]
    have b0 : bot D b d=2*(c+2*e)+2.83*d := by unfold bot; linarith
    rw [e0,b0]
    linarith only [w,yy,mul_nonneg hd (sub_nonneg.mpr yc),mul_nonneg hc hd,
      mul_nonneg he hd,sq_nonneg d]
  · rw [← ee]; exact cost
  · intro hi
    have ub : t ≤ 2/15 := by linarith only [tt,hi,sq_nonneg D,sq_nonneg (t-2/15)]
    linarith only [dev,tt,mul_nonneg (sub_nonneg.mpr ub) (add_nonneg hb hd)]

theorem toEven (W D b d c : ℝ) (s : Split W D b d c) (parity : b+d=0) :
    EvenData W D c := by
  obtain ⟨a,e,p,f,u,H,g,Z,Y,ha,hb,hc,hd,he,hp,hf,hu,hY,n,deg,pp,ff,hh,yy,w,
    cost,t,ht,tt,dev,eq⟩ := s
  have aa : a=2/3-D/4-c/2 := by linarith
  have ee : e=1/3+D/4-c/2 := by linarith
  have d0 : d=0 := by linarith
  rw [d0,mul_zero] at ff
  have f0 : f=0 := by nlinarith
  rw [d0,f0] at w
  rw [eq parity,tt,ee] at cost
  rw [aa,ee] at pp
  rw [ee] at yy
  exact ⟨p,u,H,g,hc,hu,hp,by linarith,pp,hh,cost,by linarith only [yy,w]⟩

theorem scope_bound (W D b d c : ℝ) (s : Split W D b d c)
    (large : 31/27 ≤ W → 2.36 < 8/3-D)
    (part : b+d=0 ∨ D ≤ 0.02) : W ≤ 31/27 := by
  have d0 : 0 ≤ D := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t,_,tt,_⟩ := s
    linarith only [tt,sq_nonneg D,sq_nonneg t]
  by_contra! bad
  rcases part with zero | small
  · exact (not_lt.mpr (even _ _ _ (toEven _ _ _ _ _ s zero) d0 (by linarith [large bad.le]))) bad
  · exact (not_lt.mpr (near _ _ _ _ _ (toData _ _ _ _ _ s) d0 small)) bad

theorem defect_zero (W D b d c M V R p : ℝ) (s : Split W D b d c)
    (large : 31/27 ≤ W → 2.36 < 8/3-D) (part : b+d=0 ∨ D ≤ 0.02)
    (identity : 12*(W-31/27)=16*D-(M+6*V+6*R)) (scale : 972*p=58+27*W) :
    16*D ≤ M+6*V+6*R ∧ p ≤ 89/972 := by
  have cap := scope_bound _ _ _ _ _ s large part
  constructor <;> linarith only [identity,scale,cap]

#print axioms arbitrary_axis
#print axioms link
#print axioms toData
#print axioms toEven
#print axioms scope_bound
#print axioms defect_zero
end VZero
