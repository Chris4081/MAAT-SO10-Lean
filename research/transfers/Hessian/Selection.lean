import Hessian.Inverse
import Hessian.Projector

/-! Local block diagonalization across a gap. The change of basis is
normalized to have identity diagonal blocks. This avoids solving for
eigenvectors within either cluster, where eigenvalues may coincide. -/
noncomputable section
namespace MovingTrace
open Filter Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 4200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Blocks

abbrev Core (ι : Type) := ι → ι → ℂ
abbrev Data (ι : Type) := ℝ × Core ι

def off (u : Finset ι) (K : Core ι) : Mat ι :=
  Matrix.of fun i j => if i ∈ u ↔ j ∈ u then 0 else K i j

def withinBlock (u : Finset ι) (K : Core ι) : Mat ι :=
  Matrix.of fun i j => if i ∈ u ↔ j ∈ u then K i j else 0

def frame (u : Finset ι) (K : Core ι) : Mat ι := 1 + off u K
def center (u : Finset ι) (t : ι → ℝ) (K : Core ι) : Mat ι :=
  ref t + withinBlock u K

omit [Fintype ι] in
theorem frame0 (u : Finset ι) : frame u 0 = 1 := by
  ext i j : 1
  simp [frame,off]

omit [Fintype ι] in
theorem center0 (u : Finset ι) (t : ι → ℝ) : center u t 0 = ref t := by
  ext i j : 1
  simp [center,withinBlock]

theorem commutes (u : Finset ι) (t : ι → ℝ) (K : Core ι) :
    center u t K * proj u = proj u * center u t K := by
  ext i j : 1
  by_cases e : i=j
  · subst j
    simp [proj,mul_diagonal,diagonal_mul,mul_comm]
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;>
    simp [center,proj,ref,mul_diagonal,diagonal_mul,withinBlock,hi,hj,e]

def residual (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι) (p : Data ι) : Data ι :=
  (p.1,fun i j => (frame u p.2 * center u t p.2 - T p.1 * frame u p.2) i j)

theorem origin (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι) (t0 : T 0 = ref t) :
    residual u t T 0 = 0 := by
  apply Prod.ext
  · rfl
  change (fun i j => (frame u 0 * center u t 0 - T 0 * frame u 0) i j) = 0
  rw [frame0,center0,t0,one_mul,mul_one,sub_self]

theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {K : E → Core ι} (h : ContDiffAt ℝ ω K p)
    (u : Finset ι) (t : ι → ℝ) (i j : ι) :
    ContDiffAt ℝ ω (fun x => frame u (K x) i j) p ∧
    ContDiffAt ℝ ω (fun x => center u t (K x) i j) p := by
  have e : ContDiffAt ℝ ω (fun x => K x i j) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  by_cases eq : i ∈ u ↔ j ∈ u
  · simp only [frame,center,off,withinBlock,add_apply,of_apply,if_pos eq]
    exact ⟨contDiffAt_const,contDiffAt_const.add e⟩
  simp only [frame,center,off,withinBlock,add_apply,of_apply,if_neg eq]
  exact ⟨contDiffAt_const.add e,contDiffAt_const⟩

theorem analytic (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι)
    (h : ∀ i j, ContDiffAt ℝ ω (fun r => T r i j) 0) :
    ContDiffAt ℝ ω (residual u t T) 0 := by
  have d : ContDiffAt ℝ ω (@Prod.snd ℝ (Core ι)) 0 := contDiffAt_snd
  have e (i j : ι) : ContDiffAt ℝ ω (fun x : Data ι => T x.1 i j) 0 :=
    (h i j).comp (0:Data ι) contDiffAt_fst
  unfold residual
  apply ContDiffAt.prodMk contDiffAt_fst
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Matrix.sub_apply,Matrix.mul_apply]
  apply ContDiffAt.sub
  · exact ContDiffAt.sum fun k _ => (smooth d u t i k).1.mul (smooth d u t k j).2
  exact ContDiffAt.sum fun k _ => (e i k).mul (smooth d u t k j).1

omit [Fintype ι] in
theorem tangent (u : Finset ι) (t : ι → ℝ) (K : Core ι) :
    D (fun r : ℝ => frame u (r • K)) (off u K) 0 ∧
    D (fun r : ℝ => center u t (r • K)) (withinBlock u K) 0 := by
  have line (i j : ι) : HasDerivAt (fun r : ℝ => r • K i j) (K i j) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (K i j)
  constructor <;> intro i j
  · by_cases h : i ∈ u ↔ j ∈ u <;> simp only [frame,off,of_apply,add_apply,Pi.smul_apply,h,if_true,if_false]
    · exact hasDerivAt_const _ _
    exact (line i j).const_add _
  by_cases h : i ∈ u ↔ j ∈ u <;> simp only [center,withinBlock,of_apply,add_apply,Pi.smul_apply,h,if_true,if_false]
  · exact (line i j).const_add _
  exact hasDerivAt_const _ _

def tangentMap (u : Finset ι) (t : ι → ℝ) (K : Core ι) : Mat ι :=
  off u K * ref t + withinBlock u K - ref t * off u K

theorem tangent_ker (u : Finset ι) (t : ι → ℝ) (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i)
    (K : Core ι) (h : tangentMap u t K = 0) : K = 0 := by
  funext i j
  have a := congrArg (fun M : Mat ι => M i j) h
  change K i j = 0
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;>
    simp [tangentMap,off,withinBlock,ref,hi,hj,mul_diagonal,diagonal_mul] at a
  · exact a
  · have ne : ((t j:ℂ)-t i) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (gap i hi j hj).ne
    apply (mul_eq_zero.mp (show K i j * ((t j:ℂ)-t i) = 0 from ?_)).resolve_right ne
    linear_combination a
  · have ne : ((t j:ℂ)-t i) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (gap j hj i hi).ne'
    apply (mul_eq_zero.mp (show K i j * ((t j:ℂ)-t i) = 0 from ?_)).resolve_right ne
    linear_combination a
  exact a


theorem tangent_at (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι)
    (t0 : T 0 = ref t) (K : Core ι) :
    HasDerivAt (fun r : ℝ => residual u t T (r • ((0,K):Data ι)))
      ((0, fun i j => tangentMap u t K i j):Data ι) 0 := by
  obtain ⟨ds,db⟩ := tangent u t K
  have dt : D (fun _ => ref t) 0 0 := fun _ _ => hasDerivAt_const _ _
  have lhs := ds.mul db
  have rhs := dt.mul ds
  simp only [zero_smul,frame0,center0,one_mul,mul_one,zero_add] at lhs rhs
  simp only [Prod.smul_mk,smul_zero,residual,t0]
  apply HasDerivAt.prodMk (hasDerivAt_const _ _)
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  exact (lhs i j).fun_sub (rhs i j)

theorem invertible (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι)
    (t0 : T 0 = ref t) (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i)
    {f' : Data ι →L[ℝ] Data ι} (hd : HasFDerivAt (residual u t T) f' 0)
    (q : Data ι) (z : f' q = 0) : q = 0 := by
  have d : HasDerivAt (fun r : ℝ => r • q) q 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const q
  have h : HasDerivAt (fun r : ℝ => residual u t T (r • q)) 0 0 := by
    rw [← z]
    exact HasFDerivAt.comp_hasDerivAt (l:=residual u t T) 0 (by rw [zero_smul];exact hd) d
  have a : HasDerivAt (fun r : ℝ => r • q.1) 0 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Core ι)).hasFDerivAt.comp_hasDerivAt 0 h
  have b : HasDerivAt (fun r : ℝ => r • q.1) q.1 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const q.1
  have fst0 := b.unique a
  obtain ⟨r,K⟩ := q
  change r=0 at fst0
  subst r
  have m := (tangent_at u t T t0 K).unique h
  have zero : tangentMap u t K = 0 := by
    ext i j : 1
    exact congrArg (fun p : Data ι => p.2 i j) m
  rw [tangent_ker u t gap K zero]
  rfl

end Blocks

open Blocks in
theorem selection_local (u : Finset ι) (t : ι → ℝ) (T : ℝ → Mat ι)
    (t0 : T 0 = ref t) (h : ∀ i j, ContDiffAt ℝ ω (fun r => T r i j) 0)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    ∃ S B : ℝ → Mat ι, S 0 = 1 ∧ B 0 = ref t ∧
      (∀ i j, ContDiffAt ℝ ω (fun r => S r i j) 0) ∧
      (∀ i j, ContDiffAt ℝ ω (fun r => B r i j) 0) ∧
      (∀ᶠ r in 𝓝 (0:ℝ), T r * S r = S r * B r ∧ B r * proj u = proj u * B r) := by
  have ca := analytic u t T h
  have d := (ca.differentiableAt (by simp)).hasFDerivAt
  have inv := BranchTransfer.local_inverse ca d (invertible u t T t0 gap d)
  rw [origin u t T t0] at inv
  obtain ⟨g,cg,zg,eq⟩ := inv
  let line (r : ℝ) : Data ι := (r,0)
  let K (r : ℝ) := (g (line r)).2
  have dl : ContDiffAt ℝ ω line 0 := contDiffAt_id.prodMk contDiffAt_const
  have dk : ContDiffAt ℝ ω K 0 := (cg.comp (f:=line) 0 dl).snd
  have k0 : K 0 = 0 := congrArg Prod.snd zg
  refine ⟨fun r => frame u (K r),fun r => center u t (K r),
    by simp only [k0,frame0],by simp only [k0,center0],
    fun i j => (smooth dk u t i j).1,fun i j => (smooth dk u t i j).2,?_⟩
  have sol : ∀ᶠ r in 𝓝 (0:ℝ), residual u t T (g (line r)) = line r :=
    dl.continuousAt.eventually eq
  filter_upwards [sol] with r hr
  refine ⟨?_,commutes u t _⟩
  have r0 : (g (line r)).1 = r := congrArg Prod.fst hr
  symm
  apply sub_eq_zero.mp
  ext i j : 1
  have val := congrArg (fun p : Data ι => p.2 i j) hr
  change (frame u (K r) * center u t (K r) - T (g (line r)).1 * frame u (K r)) i j = 0 at val
  rw [r0] at val
  exact val

theorem selection (u : Finset ι) (t : ι → ℝ) (Z Y : Mat ι)
    (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    ∃ S B : ℝ → Mat ι, S 0 = 1 ∧ B 0 = ref t ∧
      (∀ i j, ContDiffAt ℝ ω (fun r => S r i j) 0) ∧
      (∀ i j, ContDiffAt ℝ ω (fun r => B r i j) 0) ∧
      (∀ᶠ r in 𝓝 (0:ℝ), curve (ref t) Z Y r * S r = S r * B r ∧
        B r * proj u = proj u * B r) := by
  apply selection_local u t _ _ _ gap
  · ext i j : 1
    simp [curve]
  intro i j
  have hc : ContDiffAt ℝ ω (fun r : ℝ => (r:ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  exact (contDiffAt_const.add (hc.mul contDiffAt_const)).add ((hc.pow 2).mul contDiffAt_const)

#print axioms selection_local
#print axioms selection
end MovingTrace
