import MAATSO10.ElevenJoint

/-! Replace only the occupation spectrum and exterior masses of Further.
All the normal-frame scalars and the radius are unchanged. -/
noncomputable section
namespace MAAT.Cone.Retuned
open MAAT.Cone.Further
set_option maxHeartbeats 7800000
set_option maxRecDepth 8192

def occ (i : Axis) : ℝ :=
  n*(if i.val = 0 then 0.864 else if i.val = 1 then 0.85 else if i.val < 5 then 0.508 else
    if i.val = 5 then 0.504 else if i.val < 9 then 0.065 else 0.063)

def mass (i : Axis) : ℝ :=
  n^2*(if i.val = 0 then 0.704 else if i.val < 6 then 0.709 else
    if i.val < 9 then 0.361 else 0.348)

lemma axes : AxisData n (r^2) D₁ W₁ occ ∧ AxisProfile n W₁ occ mass ∧
    (∀ i, 2*(W₁-mass i) ≤ D₁-(8*n-6*occ 0)*occ i+4*(occ i)^2) ∧
    ∀ i, 8*(W₁-mass i) ≤ 4*(D₁-occ i*(n-occ i)) := by
  have ht : Antitone occ := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [occ,n,Fin.succ,Fin.castSucc]
  refine ⟨⟨ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals first
    | rw [sum_axes]; norm_num [mass,n,W₁]
    | intro i; fin_cases i <;> norm_num [mass,occ,D₁,W₁,n]
    | norm_num [occ,D₁,W₁,n,r]

theorem triple (u : ℝ) :
    let a := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
    0 ≤ a ∧ 20*u^6*W₁ ≤ 9*a^2 := by
  let x := |u|
  let H := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
  have hx : 0 ≤ x := abs_nonneg _
  have x3 : 0 ≤ x^3 := by positivity
  have x4 : x^4 = u^4 := by unfold x; exact (by norm_num : Even 4).pow_abs _
  have x6 : x^6 = u^6 := by unfold x; exact (by norm_num : Even 6).pow_abs _
  have h4 : 0 ≤ 3*x^2+2*0.579*x+0.579^2 := by positivity
  have hs : 1.26*n*x^3 ≤ H := by
    unfold H
    rw [← x4,← x6]
    norm_num [occ,r,n]
    linarith only [x3,sq_nonneg (x^3-0.579^3),mul_nonneg (sq_nonneg (x-0.579)) h4]
  have he : 0 ≤ 1.26*n*x^3 := by unfold n; positivity
  refine ⟨he.trans hs,?_⟩
  change 20*u^6*W₁ ≤ 9*H^2
  rw [← x6]
  have m := pow_le_pow_left₀ he hs 2
  unfold W₁ n at *
  linarith only [m,sq_nonneg (x^3)]

theorem gaps : ∀ i : Fin 9, gapTest (r^2) z Further.s0 Further.s1 (q-Further.s0-Further.s1)
    (occ i.succ) (occ i.castSucc) := by
  intro i
  fin_cases i <;> norm_num [gapTest,occ,Fin.succ,Fin.castSucc,r,z,Further.s0,Further.s1,q,n]

def H := occ 7 + occ 8 + occ 9
def L := mass 0 + mass 1 + mass 2 + mass 3 + mass 4 + mass 5 + mass 6

theorem passes :
    H = 0.193*n ∧ L = 4.61*n^2 ∧ 2*H ≤ n ∧
    L-6*W₁ ≤ 4*(n-H)*H ∧ W₁ ≤ 4*n*H-2/5*H^2 ∧
    W₁ ≤ 4*n*H-6/5*H^2 ∧ 13*W₁-L ≤ 24*n*H ∧
    7*W₁ ≤ 24*n*H + 6*occ 6*(n-occ 6) := by
  norm_num [H,L,occ,mass,W₁,n]

theorem obstruction :
    let d := Real.sqrt q
    Seven n p c r d z ∧ eighthBound n p r ∧ NinthData n p r z D₁ W₁ ∧
      AxisData n (r^2) D₁ W₁ occ ∧ AxisProfile n W₁ occ mass ∧
      1.962*n^2 ≤ p ∧ (∀ t, 0 < Wt t ∧ 4*Wt t < 3*Dt t) ∧
      (∀ t, -1 ≤ t → t ≤ 1 → testScale D₁ (r^2*q) W₁ t) ∧
      (∀ u : ℝ, let a := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
                0 ≤ a ∧ 20*u^6*W₁ ≤ 9*a^2) ∧
      W₁ ≤ 4*n*H-6/5*H^2 ∧ 13*W₁-L ≤ 24*n*H ∧
      3*(n-1)^2+Benchmark.a*p+Benchmark.b*c+0.03*c^2 < -0.00205 := by
  obtain ⟨s,e,_,f,_,_,_,_,_,_,energy⟩ := Further.obstruction
  have hn : NinthData n p r z D₁ W₁ :=
    { f with axes := ⟨occ,mass,axes.1,axes.2.1⟩ }
  exact ⟨s,e,hn,axes.1,axes.2.1,by norm_num [n,p],polynomials,cloud,triple,
    passes.2.2.2.2.2.1,passes.2.2.2.2.2.2.1,energy⟩

end MAAT.Cone.Retuned
