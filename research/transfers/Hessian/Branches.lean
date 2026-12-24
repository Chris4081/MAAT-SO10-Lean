import SymCheck.LocalData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Paper III (2) and sections 4 and 7. Exact differentiation of the
ten real pair entries, followed by a mean-value argument. -/
noncomputable section
namespace BranchTransfer
open PairBox Filter
open scoped Topology
set_option maxHeartbeats 6200000

def dd (x y : PairAmp) : Fin 5 → ℝ :=
  ![2*x 0*y 0 + 2*x 1*y 1 + 2*x 2*y 2 + 2*x 3*y 3,
    2*x 0*y 0 + 2*x 4*y 4 + 2*x 5*y 5 + 2*x 6*y 6,
    2*x 1*y 1 + 2*x 4*y 4 + 2*x 7*y 7 + 2*x 8*y 8,
    2*x 2*y 2 + 2*x 5*y 5 + 2*x 7*y 7 + 2*x 9*y 9,
    2*x 3*y 3 + 2*x 6*y 6 + 2*x 8*y 8 + 2*x 9*y 9]

def dh (x y : PairAmp) : Fin 5 → ℝ :=
  let v (i j : Fin 10) := y i*x j + x i*y j
  ![v 4 9 + v 5 8 + v 6 7,
    v 1 9 + v 2 8 + v 3 7,
    v 0 9 + v 2 6 + v 3 5,
    v 0 8 + v 1 6 + v 3 4,
    v 0 7 + v 1 5 + v 2 4]

variable {f : ℝ → PairAmp} {y : PairAmp} {s : ℝ}

def diffAt (f : ℝ → PairAmp) (y : PairAmp) (s : ℝ) :=
  ∀ i, HasDerivAt (fun r => f r i) (y i) s

theorem sqDeriv {g : ℝ → ℝ} {a : ℝ} (h : HasDerivAt g a s) :
    HasDerivAt (fun r => (g r)^2) (2*g s*a) s := by
  simpa [Pi.pow_def] using h.pow 2

theorem ddAt (h : diffAt f y s) (i : Fin 5) :
    HasDerivAt (fun r => degree (f r) i) (dd (f s) y i) s := by
  have v j := sqDeriv (h j)
  fin_cases i <;> simp only [degree,dd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.reduceFinMk] <;> repeat' first | apply HasDerivAt.add | exact v _

theorem dhAt (h : diffAt f y s) (i : Fin 5) :
    HasDerivAt (fun r => haf (f r) i) (dh (f s) y i) s := by
  have v (j k) : HasDerivAt (fun r => f r j * f r k) (y j * f s k + f s j * y k) s :=
    (h j).mul (h k)
  fin_cases i <;> simp only [haf,dh, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.reduceFinMk] <;> repeat' first | exact v _ _ | apply HasDerivAt.add

theorem gradient (x y : PairAmp) (a b c : ℝ) :
    4*(∑ i, 2*haf x i * dh x y i) =
    8*(∑ i, normal x a b c i * y i) + 4*a*(∑ i, 2*x i*y i) +
    2*b*(∑ i, 2*degree x i * dd x y i) + 2*c*(2*(dd x y 0+dd x y 1)) := by
  simp [normal,dd,dh,degree,haf,Fin.sum_univ_succ]
  ring

/-- Only stationarity at the point is needed, with no derivative assumptions
on the multipliers. The path satisfies the constraints near that point. -/
theorem envelope {L : ℝ → ℝ} {w : ℝ} (hl : HasDerivAt L w s)
    (a b c : ℝ) (h : diffAt f y s)
    (adm : ∀ᶠ r in 𝓝 s, admissible (f r) (L r)) (crit : normal (f s) a b c = 0) :
    HasDerivAt (fun r => value (f r)) (c/18*w) s := by
  have dN : HasDerivAt (fun r => ∑ i, f r i ^ 2) (∑ i, 2*f s i*y i) s :=
    HasDerivAt.fun_sum fun i _ => sqDeriv (h i)
  have dn := dN.unique ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
    (adm.mono fun _ hr => hr.1))
  have dS : HasDerivAt (fun r => ∑ i, degree (f r) i ^ 2)
      (∑ i, 2*degree (f s) i * dd (f s) y i) s :=
    HasDerivAt.fun_sum fun i _ => sqDeriv (ddAt h i)
  have ds := (dS.const_mul 27).unique ((hasDerivAt_const s (28:ℝ)).congr_of_eventuallyEq
    (adm.mono fun _ hr => hr.2.1))
  have ds' : (∑ i, 2*degree (f s) i * dd (f s) y i) = 0 := by linarith only [ds]
  have dl := (((ddAt h 0).add (ddAt h 1)).const_mul 2).unique
    (hl.congr_of_eventuallyEq (adm.mono fun _ hr => hr.2.2))
  have dW : HasDerivAt (fun r => ∑ i, haf (f r) i ^ 2)
      (∑ i, 2*haf (f s) i * dh (f s) y i) s :=
    HasDerivAt.fun_sum fun i _ => sqDeriv (dhAt h i)
  have g := gradient (f s) y a b c
  rw [crit,dn,ds',dl] at g
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,zero_add] at g
  have e := (((dW.const_mul 4).add_const (58/27)).div_const 36)
  rw [g,show 2*c*w/36 = c/18*w by ring] at e
  exact e


theorem slope (a b c : ℝ) (h : diffAt f y s)
    (adm : ∀ᶠ r in 𝓝 s, admissible (f r) r) (crit : normal (f s) a b c = 0) :
    HasDerivAt (fun r => value (f r)) (c/18) s := by
  simpa only [mul_one] using envelope (hasDerivAt_id' s) a b c h adm crit

def I := Set.Icc (2.562045564859 - 1e-8 : ℝ) (2.562045564859 + 1e-8)
def minusc : ℝ := 0.265538765906
def plusc : ℝ := 0.388310108043

/-- Precisely what the interval continuation must supply for the comparison.
Only the c-coordinate of each multiplier box is needed. -/
structure Continuation (f : ℝ → PairAmp) (m : ℝ) : Prop where
  smooth : ∀ s ∈ I, ∃ y, diffAt f y s
  adm : ∀ s ∈ I, ∀ᶠ r in 𝓝 s, admissible (f r) r
  crit : ∀ s ∈ I, ∃ a b c, normal (f s) a b c = 0 ∧ |c-m| ≤ 1e-7

def contrast (u v : ℝ → PairAmp) (r : ℝ) := value (v r) - value (u r)

theorem speed {u v : ℝ → PairAmp}
    (hu : Continuation u minusc) (hv : Continuation v plusc)
    (r : ℝ) (hr : r ∈ I) :
    DifferentiableAt ℝ (contrast u v) r ∧
    0.006820618 < deriv (contrast u v) r ∧ deriv (contrast u v) r < 0.006820642 := by
  obtain ⟨yu,du⟩ := hu.smooth r hr
  obtain ⟨yv,dv⟩ := hv.smooth r hr
  obtain ⟨a,b,c,hc,h⟩ := hu.crit r hr
  obtain ⟨d,e,k,hk,l⟩ := hv.crit r hr
  have g : HasDerivAt (contrast u v) (k/18-c/18) r :=
    (slope d e k dv (hv.adm r hr) hk).sub (slope a b c du (hu.adm r hr) hc)
  refine ⟨g.differentiableAt,?_⟩
  rw [g.deriv]
  unfold minusc at h
  unfold plusc at l
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  constructor <;> linarith only [h₁,h₂,l₁,l₂]

theorem secant {u v : ℝ → PairAmp}
    (hu : Continuation u minusc) (hv : Continuation v plusc)
    {r t : ℝ} (hr : r ∈ I) (ht : t ∈ I) (hlt : r < t) :
    0.006820618 < (contrast u v t - contrast u v r)/(t-r) ∧
    (contrast u v t - contrast u v r)/(t-r) < 0.006820642 := by
  have i : Set.Icc r t ⊆ I := Set.Icc_subset_Icc hr.1 ht.2
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (contrast u v) (deriv (contrast u v)) hlt
    (fun s hs => (speed hu hv s (i hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (speed hu hv s (i (Set.Ioo_subset_Icc_self hs))).1.hasDerivAt)
  rw [← h]
  exact (speed hu hv x (i (Set.Ioo_subset_Icc_self hx))).2

theorem ordering {u v : ℝ → PairAmp}
    (hu : Continuation u minusc) (hv : Continuation v plusc) :
    StrictMonoOn (contrast u v) I := by
  intro r hr t ht hlt
  have pos : 0 < (contrast u v t - contrast u v r)/(t-r) :=
    lt_trans (by norm_num) (secant hu hv hr ht hlt).1
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hlt)).mp pos)

/-- The isolated Lean root becomes precisely one crossing on I for any
two certified stationary continuations passing through the respective states. -/
theorem anchored :
    ∃ z : PairBox.X, Valid z ∧ gap (minus z) ∧ gap (plus z) ∧
      2.56204556485920824162892578 < z 18 ∧ z 18 < 2.56204556485920824162892580 ∧
      z 18 ∈ I ∧
      ∀ u v : ℝ → PairAmp, Continuation u minusc → Continuation v plusc →
        u (z 18) = minus z → v (z 18) = plus z →
        (∀ r ∈ I, (value (u r) = value (v r) ↔ r = z 18) ∧
          (r < z 18 → value (v r) < value (u r)) ∧
          (z 18 < r → value (u r) < value (v r))) := by
  obtain ⟨z,h,gu,gv,_,_,e,lo,hi,_⟩ := localized
  have hz : z 18 ∈ I := by
    constructor <;> linarith only [lo,hi]
  refine ⟨z,h,gu,gv,lo,hi,hz,?_⟩
  intro u v hu hv u0 v0 r hr
  have root : contrast u v (z 18) = 0 := by simp [contrast,u0,v0,e]
  have mono := ordering hu hv
  refine ⟨⟨fun eq => mono.injOn hr hz (by rw [root]; simp [contrast,eq]), ?_⟩,?_,?_⟩
  · intro eq
    rw [eq,u0,v0,e]
  · intro lt
    have k := mono hr hz lt
    rw [root] at k
    exact sub_neg.mp k
  · intro lt
    have k := mono hz hr lt
    rw [root] at k
    exact sub_pos.mp k

end BranchTransfer

#print axioms BranchTransfer.slope
#print axioms BranchTransfer.secant
#print axioms BranchTransfer.anchored
