import Mathlib.Tactic
noncomputable section
namespace VB
set_option maxHeartbeats 4500000

-- Positive semidefiniteness in the two scalar coordinates.
theorem quad (a b l x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : l^2 ≤ a*b) :
    2*l*x*y ≤ a*x^2+b*y^2 := by
  rcases ha.eq_or_lt with he|hp
  · have hz : l = 0 := by nlinarith
    subst l
    linarith only [mul_nonneg ha (sq_nonneg x),mul_nonneg hb (sq_nonneg y)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (a*x-l*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

-- Equivalent to taking any upper bound on Cloud's maximum of two eigenvalues.
def Allows (L K l M : ℝ) : Prop :=
  L ≤ M ∧ K ≤ M ∧ l^2 ≤ (M-L)*(M-K) ∧
  (K+l ≤ M ∨ (4/3 ≤ M ∧ l^2 ≤ (M-4/3)*(M-20/21)))

theorem cloudM (L K l : ℝ) :
    Allows L K l (max (min (8/7+Real.sqrt ((4/21)^2+l^2)) (K+l))
      ((L+K+Real.sqrt ((L-K)^2+4*l^2))/2)) := by
  set r := Real.sqrt ((L-K)^2+4*l^2)
  set s := Real.sqrt ((4/21)^2+l^2)
  have hr : r^2=(L-K)^2+4*l^2 := Real.sq_sqrt (by positivity)
  have hs : s^2=(4/21)^2+l^2 := Real.sq_sqrt (by positivity)
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have ra : L ≤ (L+K+r)/2 := by nlinarith [sq_nonneg l]
  have rb : K ≤ (L+K+r)/2 := by nlinarith [sq_nonneg l]
  have sc : 4/3 ≤ 8/7+s := by nlinarith [sq_nonneg l]
  generalize hm : max (min (8/7+s) (K+l)) ((L+K+r)/2) = M
  have ha := hm ▸ le_max_right (min (8/7+s) (K+l)) ((L+K+r)/2)
  have hb : min (8/7+s) (K+l) ≤ M := hm ▸ le_max_left _ _
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have h := mul_le_mul (sub_le_sub_right ha L) (sub_le_sub_right ha K)
      (sub_nonneg.mpr rb) (sub_nonneg.mpr (ra.trans ha))
    linarith only [hr,h]
  · rcases min_le_iff.mp hb with h | h
    · right
      have hh := mul_le_mul (sub_le_sub_right h (4/3)) (sub_le_sub_right h (20/21))
        (by linarith) (by linarith)
      exact ⟨by linarith,by linarith only [hs,hh]⟩
    · exact Or.inl h

-- x,y are the norms in sectors 0,2. P,Q are the split masses in sector 1.
structure Pieces (L K d j f : ℝ) where
  x : ℝ
  y : ℝ
  P : ℝ
  Q : ℝ
  A : ℝ
  B : ℝ
  mid : ℝ
  cross : ℝ
  pos : 0 ≤ P ∧ 0 ≤ Q
  weights : B ≤ A ∧ A ≤ 4/3 ∧ A+B ≤ 16/7
  sum : d=x^2+y^2+P+Q
  left : mid ≤ A*P+B*Q
  cap : mid ≤ K*(P+Q)
  prod : j ≤ L*x^2+mid+K*y^2
  pair : f ≤ 2*x*y+cross
  small : cross ≤ P+Q
  large : Q ≤ P → cross^2 ≤ 4*P*Q

theorem support {L K d j f : ℝ} (s : Pieces L K d j f)
    (l M : ℝ) (hl : 0 ≤ l) (allow : Allows L K l M) : j+l*f ≤ M*d := by
  obtain ⟨x,y,P,Q,A,B,i,t,⟨hp,hq⟩,⟨ba,aa,ab⟩,sum,left,cap,prod,pair,small,large⟩ := s
  obtain ⟨lm,km,det,alt⟩ := allow
  have two := quad (M-L) (M-K) l x y (sub_nonneg.mpr lm) (sub_nonneg.mpr km) det
  have mid : i+l*t ≤ M*(P+Q) := by
    rcases alt with a|⟨ma,mb⟩
    · linarith only [cap,mul_le_mul_of_nonneg_left small hl,mul_le_mul_of_nonneg_right a (add_nonneg hp hq)]
    rcases le_total Q P with q|p
    · have h := large q
      have hh : l*t ≤ (M-4/3)*P+(M-20/21)*Q := by
        by_contra! hbad
        have nn : 0 ≤ (M-4/3)*P+(M-20/21)*Q := by
          exact add_nonneg (mul_nonneg (by linarith) hp) (mul_nonneg (by linarith) hq)
        linarith only [sq_nonneg ((M-4/3)*P-(M-20/21)*Q),
          mul_le_mul_of_nonneg_left h (sq_nonneg l),mul_le_mul_of_nonneg_right mb (mul_nonneg hp hq),
          mul_pos (sub_pos.mpr hbad) (show 0 < l*t+((M-4/3)*P+(M-20/21)*Q) by linarith)]
      linarith only [hh,left,mul_le_mul_of_nonneg_right aa (sub_nonneg.mpr q),
        mul_le_mul_of_nonneg_right ab hq]
    · have lo : l ≤ M-8/7 := by nlinarith
      linarith only [left,mul_le_mul_of_nonneg_left small hl,
        mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr p),
        mul_le_mul_of_nonneg_right ab (add_nonneg hp hq),
        mul_le_mul_of_nonneg_right lo (add_nonneg hp hq)]
  rw [sum]
  linarith only [two,mid,prod,mul_le_mul_of_nonneg_left pair hl]

-- A single affine envelope, no subdivision of the Lambda interval.
theorem line (L r : ℝ) (h : r^2 ≤ L*(1-L)) (hi : L ≤ 1) :
    Allows L (1+r) (1/5) (1.7175-0.298*L) := by
  have t : 0.0478+0.0736*(L-0.674)+0.9*(L-0.674)^2 ≤
      (1.7175-0.298*L)-(1+r) := by
    linarith only [h,sq_nonneg (r-0.46875),sq_nonneg (L-0.6752),sq_nonneg (L-0.674)]
  have a : 0.419 ≤ 1.7175-0.298*L-L := by linarith
  refine ⟨by linarith,by linarith only [t,sq_nonneg (L-0.674),sq_nonneg (L-0.633)],?_,Or.inr ⟨by linarith,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 1.7175-0.298*L-L by linarith),
      mul_le_mul_of_nonneg_right a (sq_nonneg (L-0.674)),sq_nonneg (L-0.674),sq_nonneg (L-0.6743)]
  · linarith only [hi,sq_nonneg (L-1)]
#print axioms quad
#print axioms cloudM
#print axioms support
#print axioms line
end VB
