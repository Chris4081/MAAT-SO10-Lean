import Global.ScalarTail

/- Adapted from research/purity/lean/FreshCuts.lean. The second dilation,
   nested witnesses and quadratic envelope coincide with SharedR. -/
noncomputable section
namespace FreshCap
open SharedR DoubleStep
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def First (W j t R : ℝ) : Prop :=
  ∃ q x : ℝ, q ≤ t ∧ R ≤ 4*x*(1-j-x) ∧
    Base (1+119/50*j) (169/50*W-119/50*R) (169/50*q-119/50*x)

theorem first_cut (W j t R : ℝ) (hw : 1.2425 ≤ W) (hj : 0.08 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : First W j t R) :
    19497/50000 < t+57/50*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 19497/50000-57/50*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg (19497/50000-57/50*j-q),sq_nonneg (x-(-41787*j/97735 + 20111*q/19547 + 313/19547)),sq_nonneg (j-7178888127331/42729933708500)]
#print axioms first_cut

theorem second_cut (W j t R : ℝ) (hw : 1.2425 ≤ W) (hj : 0.08 ≤ j)
    (floor : W-R ≤ 6*j*(1-j)) (h : Second W j t R) :
    13057/25000 < t+21/10*j := by
  obtain ⟨q,x,qu,rr,b⟩ := h
  have scaled := base _ _ _ b
  by_contra! h
  have z : 0 ≤ 13057/25000-21/10*j-q := by linarith
  linarith only [hw,rr,scaled,floor,z,mul_nonneg (sub_nonneg.mpr hj) z,
    sq_nonneg (13057/25000-21/10*j-q),sq_nonneg (x-(-521698*j/1252245 + 254549*q/250449 + 840/83483)),sq_nonneg (j-438783555208/4126874760955)]
#print axioms second_cut

theorem major (W j r u x R : ℝ) (hj : 0.08 ≤ j) (floor : W-R ≤ 6*j*(1-j))
    (rr : R ≤ 4*x*(1-j-x))
    (a : Again (1+1.44*j) (2.44*W-1.44*R) (2.44*r-1.44*x) (2.44*u-1.44*x))
    (z : ℝ) (hz : r ≤ z) : W ≤ Q j z u := by
  have p := (again _ _ _ _ a).trans (grow _ _ (2.44*z-1.44*x) _
    (by linarith only [hj]) a.1 a.2.1 (by linarith only [hz]))
  unfold G at p
  unfold Q
  linarith only [floor,rr,p,sq_nonneg (x-(-855080875*j/1422939467 - 1501477607*z/5691757868 + 1374448950*u/1422939467 + 112200000/1422939467))]

theorem nested_cut (W j t z R : ℝ) (hw : 1.2425 ≤ W) (hj : 0.08 ≤ j)
    (jt : j ≤ t) (tz : t ≤ z) (floor : W-R ≤ 6*j*(1-j)) (h : Nested W j t z R) :
    0.75719 < z+1.2*t+1.6*j := by
  obtain ⟨r,u,x,rt,uz,rr,a⟩ := h
  have m := major W j r u x R hj floor rr a
  by_contra! bad
  let e : ℝ := (0.75719-1.6*j)*5/11
  let f : ℝ := 0.75719-2.8*j
  have E : Q j e e < 1.2425 := by
    unfold Q e
    linarith only [sq_nonneg (j-217352214965789933/1213523586713984000)]
  have F : Q j j f < 1.2425 := by
    unfold Q f
    linarith only [sq_nonneg (j-651435294607295962/3818142100602124375)]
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
  let y : ℝ := (0.75719-1.6*j-u)*5/6
  have t2 := m y (by unfold y; linarith only [bad,rt,uz])
  let D : ℝ := 6315196312779847*j/6127888814635500 - 15671424307796387057/122557776292710000000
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

#print axioms major
#print axioms nested_cut
end FreshCap
