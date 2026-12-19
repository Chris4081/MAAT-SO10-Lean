import MAATSO10.ElevenWeighted

/-! A scalar obstruction with explicit sector variables for the minimal cut. No existence of a four-form is asserted.
The common field amplitude is 39/40. Every displayed constant is exact. -/
noncomputable section
namespace MAAT.Cone.LastThree
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

def n : ℝ := 0.975^2
def r : ℝ := 0.975*0.548
def q : ℝ := n-r^2
def z : ℝ := n*0.57
def c : ℝ := -0.975^3*2.4
def D₁ : ℝ := n^2*1.499252
def W₁ : ℝ := n^2*0.71
def p : ℝ := n^2*2.288504
def s0 : ℝ := n*0.028
def s1 : ℝ := n*0.003
def b₁ : ℝ := n^2*0.075408512
def occ (i : Axis) : ℝ :=
  n*(if i.val < 2 then 0.866 else if i.val < 6 then 0.495 else 0.072)
def mass (i : Axis) : ℝ :=
  n^2*(if i.val < 2 then 0.695 else if i.val < 6 then 0.707 else 0.3655)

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

def Dt (t : ℝ) := D₁-(1-t^2)*r^2*(4*q+4*s0+2*s1)
def Wt (t : ℝ) := W₁-4*(1-t)*b₁+4*(1-t)^2*r^2*s0

theorem polynomials (t : ℝ) : 0 < Wt t ∧ 4*Wt t < 3*Dt t := by
  unfold Wt Dt D₁ W₁ b₁ s0 s1 q n r
  constructor
  · linarith only [sq_nonneg (t+3.48),sq_nonneg (t+3.49)]
  · linarith only [sq_nonneg (t-0.188),sq_nonneg (t-0.189)]

theorem cloud (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1) : testScale D₁ (r^2*q) W₁ t := by
  have cs : b₁^2 ≤ W₁*(r^2*s0) := by norm_num [b₁,W₁,n,r,s0]
  have hw : 0 ≤ W₁ := by norm_num [W₁,n]
  have hs : 0 ≤ s0 := by norm_num [s0,n]
  have hv : 0 ≤ s1 := by norm_num [s1,n]
  have gram := Tenth.gram t _ _ _ _ hw (mul_nonneg (sq_nonneg r) hs) cs
  have y := Tenth.family t (r^2) q s0 s1 D₁ W₁ b₁ (Dt t) (Wt t) lo hi
    (sq_nonneg r) hv rfl rfl (polynomials t).2.le gram
  unfold testScale
  linarith only [y]

theorem triple (u : ℝ) :
    let a := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
    0 ≤ a ∧ 20*u^6*W₁ ≤ 9*a^2 := by
  let x := |u|
  let H := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
  have hx : 0 ≤ x := abs_nonneg _
  have x3 : 0 ≤ x^3 := by positivity
  have x4 : x^4 = u^4 := by unfold x; exact (by norm_num : Even 4).pow_abs _
  have x6 : x^6 = u^6 := by unfold x; exact (by norm_num : Even 6).pow_abs _
  have h4 : 0 ≤ 3*x^2+2*0.58*x+0.58^2 := by positivity
  have hs : 1.259*n*x^3 ≤ H := by
    unfold H
    rw [← x4,← x6]
    norm_num [occ,r,n]
    linarith only [x3,sq_nonneg (x^3-0.58^3),mul_nonneg (sq_nonneg (x-0.58)) h4]
  have he : 0 ≤ 1.259*n*x^3 := by unfold n; positivity
  refine ⟨he.trans hs,?_⟩
  change 20*u^6*W₁ ≤ 9*H^2
  rw [← x6]
  have m := pow_le_pow_left₀ he hs 2
  unfold W₁ n at *
  linarith only [m,sq_nonneg (x^3)]

theorem gaps : ∀ i : Fin 9, gapTest (r^2) z s0 s1 (q-s0-s1)
    (occ i.succ) (occ i.castSucc) := by
  intro i
  fin_cases i <;> norm_num [gapTest,occ,Fin.succ,Fin.castSucc,r,z,s0,s1,q,n]

theorem obstruction :
    let d := Real.sqrt q
    Seven n p c r d z ∧ eighthBound n p r ∧
      D₁+4*r^2*(3*|z|-2*q) ≤ p ∧ NinthData n p r z D₁ W₁ ∧
      |c| ≤ 3*r*d^2+3.85*d^3 ∧ |z| ≤ q-s0-s1 ∧ 1.962*n^2 ≤ p ∧
      (∀ t, 0 < Wt t ∧ 4*Wt t < 3*Dt t) ∧
      (∀ t, -1 ≤ t → t ≤ 1 → testScale D₁ (r^2*q) W₁ t) ∧
      (∀ u : ℝ, let a := 2*n-(1-u^4)*(occ 0+occ 1+occ 2)+(1-3*u^4+2*u^6)*r^2
                0 ≤ a ∧ 20*u^6*W₁ ≤ 9*a^2) ∧
      3*(n-1)^2+Benchmark.a*p+Benchmark.b*c+0.03*c^2 < -0.00036 := by
  let d := Real.sqrt q
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = q := Real.sq_sqrt (by norm_num [q,n,r])
  have hm : 0.8 ≤ d := by unfold q n r at hs; nlinarith only [hd,hs]
  have hc : |c| ≤ 3*r*d^2+3.85*d^3 := by
    rw [show d^3=d^2*d by ring,hs]
    norm_num [c,r,q,n]
    linarith only [hm]
  have hc' : |c| ≤ 3*r*d^2+5.59*d^3 := by linarith only [hc,pow_nonneg hd 3]
  dsimp only
  generalize he : Real.sqrt q = v
  unfold d at hd hs hc hc'
  rw [he] at hd hs hc hc'
  refine ⟨⟨⟨?_,hd,?_,?_,?_,hc',?_,?_⟩,?_,?_⟩,?_,?_,
    ⟨⟨occ,mass,axes.1,axes.2.1⟩,?_,?_,?_,?_,?_⟩,hc,?_,?_,polynomials,cloud,triple,?_⟩
  all_goals try rw [hs]
  all_goals norm_num [seventhBound,eighthBound,max_def,Benchmark.a,Benchmark.b,
    c,D₁,W₁,p,z,r,q,n,s0,s1]

def H := occ 7 + occ 8 + occ 9
def L := mass 0 + mass 1 + mass 2 + mass 3 + mass 4 + mass 5 + mass 6

theorem passes :
    H = 0.216*n ∧ L = 4.5835*n^2 ∧ 2*H ≤ n ∧
    L-6*W₁ ≤ 4*(n-H)*H ∧ W₁ ≤ 4*n*H-2/5*H^2 ∧
    W₁ ≤ 4*n*H-6/5*H^2 ∧ 13*W₁-L ≤ 24*n*H ∧
    7*W₁ ≤ 24*n*H + 6*occ 6*(n-occ 6) := by
  norm_num [H,L,occ,mass,W₁,n]

/-- Normalized sector data. The squared triangle tests imply the Young
bounds for every positive weight. No realizability assertion. -/
theorem sectors :
    let a : ℝ := 0.831
    let b : ℝ := 0.128
    let c : ℝ := 0.035
    let d : ℝ := 0.006
    let m₁ : ℝ := 0.4035
    let m₂ : ℝ := 0.2265
    let m₃ : ℝ := 0.08
    let u : ℝ := 0.02
    let v : ℝ := 0.021
    a+b+c+d = 1 ∧ H = (b+2*c+3*d)*n ∧ W₁ = (m₁+m₂+m₃)*n^2 ∧
    L = (7*m₁+6*m₂+5*m₃)*n^2 ∧ m₁ ≤ 4*a*b ∧ 3*u ≤ 4*b^2 ∧
    (m₂-4*a*c-u)^2 ≤ 16*a*c*u ∧ (m₃-4*a*d-v)^2 ≤ 16*a*d*v ∧
    ∀ t : ℝ, 5*(u+t*v) ≤ 9*(b+t*c)^2 := by
  norm_num [H,L,occ,mass,W₁,n]
  intro t
  linarith only [sq_nonneg (t-1.10),sq_nonneg (t-1.11)]

end MAAT.Cone.LastThree
