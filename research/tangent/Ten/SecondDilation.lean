import Ten.SecondTangent

/- Product dilation of two orbitals. Coordinates in both receive the
   product, not the sum, of the dilation factors. No disjointness of
   supports and no diagonal hypothesis on the deformed state. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
set_option maxHeartbeats 6700000

def dilate (x : Input) (i : Orb) (r : ℝ) := line x (axisDir x i) r

def crossDil (x : Input) (i j : Orb) (u v : ℝ) := dilate (dilate x i u) j v

def strength (u : ℝ) := 2*u+u^2

def pairDir (x : Input) (i j : Orb) (a b : ℝ) : Input :=
  (a*b) • axisDir (axisDir x i) j

def tri (x : Input) (i j l : Orb) : ℝ :=
  ∑ A : Finset Orb, if l ∈ A ∧ j ∈ A ∧ i ∈ A then ‖load x A‖^2 else 0

def joint (x : Input) (i j : Orb) := CPair.joint (load x) i j

def occShift (x : Input) (i j : Orb) (c d : ℝ) (l : Orb) :=
  c*joint x i l + d*joint x j l + c*d*tri x i j l

def normShift (x : Input) (i j : Orb) (c d : ℝ) :=
  c*t x i + d*t x j + c*d*joint x i j

def triCharge (x : Input) (i j : Orb) := ∑ l, t x l * tri x i j l

theorem product_line (x : Input) (i j : Orb) (a b r : ℝ) :
    crossDil x i j (r*a) (r*b) =
      line x (twoDirection x i j a b + r • pairDir x i j a b) r := by
  ext l
  by_cases e : i ∈ (numbering l).val <;> by_cases f : j ∈ (numbering l).val <;>
    simp [crossDil,dilate,line,axisDir,pairDir,twoDirection,Complex.real_smul,e,f] <;> ring

theorem dilate_w (x : Input) (i j : Orb) (u : ℝ) :
    w (dilate x i u) j = w x j + strength u * CPair.shared (load x) j i := by
  rw [w,dilate,axisDilation,CPair.dil_inc,w,strength]
  ring

theorem product_w (x : Input) (i j : Orb) (u v : ℝ) :
    W (crossDil x i j u v) =
      W x + strength u*w x i + strength v*w x j +
        strength u * strength v * CPair.shared (load x) j i := by
  rw [crossDil,dilate,axisWedgeExact,dilate_w,dilate,axisWedgeExact,strength,strength]
  ring

theorem dilate_n (x : Input) (i : Orb) (u : ℝ) :
    N (dilate x i u) = N x + strength u*t x i := by
  rw [N,← load_norm,dilate,axisDilation,CPair.dil_norm,load_norm,N,strength,t]
  ring

theorem dilate_t (x : Input) (i j : Orb) (u : ℝ) :
    t (dilate x i u) j = t x j + strength u*joint x i j := by
  rw [t,dilate,axisDilation,CPair.dil_occ,CPair.joint_sym,t,strength,joint]
  ring

theorem product_n (x : Input) (i j : Orb) (u v : ℝ) :
    N (crossDil x i j u v) =
      N x + normShift x i j (strength u) (strength v) := by
  rw [crossDil,dilate_n,dilate_n,dilate_t,normShift]
  ring

theorem dilate_joint (x : Input) (i j l : Orb) (u : ℝ) :
    joint (dilate x i u) j l = joint x j l + strength u*tri x i j l := by
  rw [joint,dilate,axisDilation,joint]
  unfold CPair.joint tri
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases a : l ∈ A <;> by_cases b : j ∈ A <;> by_cases c : i ∈ A <;>
    simp [strength,CPair.dil,a,b,c,mul_pow,-Complex.ofReal_add]
  ring

theorem product_t (x : Input) (i j : Orb) (u v : ℝ) (l : Orb) :
    t (crossDil x i j u v) l =
      t x l + occShift x i j (strength u) (strength v) l := by
  rw [crossDil,dilate_t,dilate_t,dilate_joint,occShift]
  ring

theorem corr_h (x : Input) (i : Orb) :
    (∑ l, t x l * joint x i l) = h x i + (56/27)*t x i := by
  unfold joint CPair.joint
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold h
  conv_rhs => rhs; rw [t,CPair.occ_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi,true_and,if_true,mul_ite,mul_zero,
      Finset.sum_ite_mem,Finset.univ_inter,← Finset.sum_mul]
    unfold occSum t
    ring
  · simp [hi]

theorem product_s (x : Input) (dg : Diag x) (i j : Orb) (u v : ℝ) :
    let c := strength u
    let d := strength v
    56/27 + 2*(c*(h x i + (56/27)*t x i) + d*(h x j + (56/27)*t x j)
      + c*d*triCharge x i j) + (∑ l, (occShift x i j c d l)^2) ≤
        S (crossDil x i j u v) := by
  dsimp only
  rw [S_purity]
  apply le_trans _ (Slater.diag_lower _)
  change _ ≤ ∑ l, t (crossDil x i j u v) l ^ 2
  unfold Diag at dg
  rw [← corr_h,← corr_h]
  conv_lhs => lhs; lhs;rw [← dg]
  unfold triCharge
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [product_t,occShift]
  exact le_of_eq (by ring)


end Ten
#check Ten.product_line
#print axioms Ten.product_line
#check Ten.dilate_w
#print axioms Ten.dilate_w
#check Ten.product_w
#print axioms Ten.product_w
#check Ten.dilate_n
#print axioms Ten.dilate_n
#check Ten.dilate_t
#print axioms Ten.dilate_t
#check Ten.product_n
#print axioms Ten.product_n
#check Ten.dilate_joint
#print axioms Ten.dilate_joint
#check Ten.product_t
#print axioms Ten.product_t
#check Ten.corr_h
#print axioms Ten.corr_h
#check Ten.product_s
#print axioms Ten.product_s
