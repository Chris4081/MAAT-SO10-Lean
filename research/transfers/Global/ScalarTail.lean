import Cascade
/- From research/purity/lean/Shared.lean. Use DoubleStep.Base from the
   addendum instead of the identically defined SharedR.Base. -/
noncomputable section
namespace SharedR
open DoubleStep
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def First (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+233/100*j) (333/100*W-233/100*R) (333/100*q-233/100*x)

theorem first_cut (W j t R : ℝ) (hw : 251/200 ≤ W) (hj : 0.09 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : First W j t R) :
    1977/5000 < t+57/50*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 1977/5000-57/50*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg (1977/5000-57/50*j-q),sq_nonneg (x-(-161298*j/376885 + 77589*q/75377 + 1224/75377)),sq_nonneg (j-2916857306408/16931895535175)]
#print axioms first_cut

def Second (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+457/100*j) (557/100*W-457/100*R) (557/100*q-457/100*x)

theorem second_cut (W j t R : ℝ) (hw : 251/200 ≤ W) (hj : 0.09 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : Second W j t R) :
    26539/50000 < t+21/10*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 26539/50000-21/10*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg (26539/50000-21/10*j-q),sq_nonneg (x-(-521698*j/1252245 + 254549*q/250449 + 840/83483)),sq_nonneg (j-466455760808/4126874760955)]
#print axioms second_cut

-- b = smallest occupation after the first scaling.
-- v is the adjusted Rayleigh upper witness in the second scaling.
def Again (N W b v : ℝ) : Prop :=
  0 ≤ b ∧ 2*v ≤ N ∧ ∃ x R : ℝ,
  R ≤ 4*x*(N-b-x) ∧ Base (N+1.07*b) (2.07*W-1.07*R) (2.07*v-1.07*x)

def G (N b v : ℝ) : ℝ :=
  (9/5*(N+1.07*b)^2+1.07*(N-b)^2-20*100/935*(2.07*v-0.935*N+0.107*b)^2)*100/207

theorem again (N W b v : ℝ) (h : Again N W b v) : W ≤ G N b v := by
  obtain ⟨_,_,x,R,z,p⟩ := h
  unfold G
  linarith only [base _ _ _ p,z,sq_nonneg (x-(5*2.07*v-2*2.07*b)*100/935)]

theorem grow (N b c v : ℝ) (h : 0 ≤ N) (hb : 0 ≤ b) (hv : 2*v ≤ N)
    (lo : b ≤ c) : G N b v ≤ G N c v := by
  unfold G
  have p := sub_nonneg.mpr lo
  linarith only [mul_nonneg p hb,mul_nonneg p h,mul_nonneg p (sub_nonneg.mpr hv),sq_nonneg (c-b)]

def Nested (W j t z R : ℝ) : Prop :=
  ∃ r u x : ℝ, r ≤ t ∧ u ≤ z ∧ R ≤ 4*x*(1-j-x) ∧
    Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x)

def Q (j r u : ℝ) : ℝ := 31254803632*j^2/123795733629 + 8006578777922*j*r/3094893340725 - 1663049709024*j*u/1031631113575 + 214367572052*j/123795733629 + 161889653052221*r^2/55708080133050 - 10100811020144*r*u/3094893340725 + 581997617062*r/1114161602661 - 3129648097476*u^2/1031631113575 + 438986516348*u/123795733629 + 188385872500/1114161602661

theorem major (W j r u x R : ℝ) (hj : 0.09 ≤ j) (floor : W-R ≤ 6*j*(1-j))
    (rr : R ≤ 4*x*(1-j-x))
    (a : Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x))
    (z : ℝ) (hz : r ≤ z) : W ≤ Q j z u := by
  have p := (again _ _ _ _ a).trans (grow _ _ (2.44*z-1.44*x) _
    (by linarith only [hj]) a.1 a.2.1 (by linarith only [hz]))
  unfold G at p
  unfold Q
  linarith only [floor,rr,p,sq_nonneg (x-(-855080875*j/1422939467 - 1501477607*z/5691757868 + 1374448950*u/1422939467 + 112200000/1422939467))]

theorem nested_cut (W j t z R : ℝ) (hw : 251/200 ≤ W) (hj : 0.09 ≤ j)
    (jt : j ≤ t) (tz : t ≤ z) (floor : W-R ≤ 6*j*(1-j)) (h : Nested W j t z R) :
    0.76875 < z+1.2*t+1.6*j := by
  obtain ⟨r,u,x,rt,uz,rr,a⟩ := h
  have m := major W j r u x R hj floor rr a
  by_contra! bad
  let e : ℝ := (0.76875-1.6*j)*5/11
  let f : ℝ := 0.76875-2.8*j
  have E : Q j e e < 251/200 := by
    unfold Q e
    linarith only [sq_nonneg (j-1805778162474701/9708188693711872)]
  have F : Q j j f < 251/200 := by
    unfold Q f
    linarith only [sq_nonneg (j-1139803092014554/6109027360963399)]
  by_cases small : u ≤ e
  · have t1 := m e (by unfold e; linarith only [bad,rt,tz])
    have step : Q j e u ≤ Q j e e := by
      have n := sub_nonneg.mpr small
      have p := mul_nonneg n (sub_nonneg.mpr hj)
      have v := sq_nonneg (e-u)
      unfold Q
      unfold e at *
      linarith only [n,p,v]
    exact (not_lt.mpr hw) ((t1.trans step).trans_lt E)
  have l := sub_nonneg.mpr (le_of_not_ge small)
  have h : 0 ≤ f-u := by unfold f; linarith only [bad,uz,jt]
  have w := mul_nonneg l h
  let y : ℝ := (0.76875-1.6*j-u)*5/6
  have t2 := m y (by unfold y; linarith only [bad,rt,uz])
  let D : ℝ := 6315196312779847*j/6127888814635500 - 104309594682010007/588277326205008000
  by_cases pos : 0 ≤ D
  · have step : Q j y u ≤ Q j j f := by
      have p := mul_nonneg h pos
      unfold Q y f
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt F)
  · have step : Q j y u ≤ Q j e e := by
      have p := mul_nonneg l (neg_nonneg.mpr (le_of_not_ge pos))
      unfold Q y e
      unfold e f D at *
      linarith only [p,w]
    exact (not_lt.mpr hw) ((t2.trans step).trans_lt E)

#print axioms again
#print axioms grow
#print axioms major
#print axioms nested_cut
end SharedR
