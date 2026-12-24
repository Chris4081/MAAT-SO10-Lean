import Hessian.Selection
import Hessian.Construct
import Hessian.Separate
import Hessian.Principal

/- No projector is part of the input. The orbital statistic is defined as
   the sum of the k largest eigenvalues with multiplicity. -/
noncomputable section
namespace FieldHessian
open Filter Purity16 MovingTrace Matrix
open scoped Topology ComplexConjugate ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

theorem hermitian (x : X) : (T x).IsHermitian := by
  have b := (positive_density (tensorX x) 1).isHermitian
  unfold T Matrix.IsHermitian
  rw [conjTranspose_smul,b.eq]
  simp

def spectralL (k : ℕ) (x : X) := total (hermitian x).eigenvalues k
def intrinsic (a b c : ℝ) (k : ℕ) (x : X) :=
  W x - 4*a*N x - b*S x - 2*c*spectralL k x

theorem principal_curve {ι : Type} [Fintype ι] [DecidableEq ι] (u : Finset ι) (t : ι → ℝ)
    (Q : ℝ → Mat ι) (Z Y : Mat ι) (eq : Q = curve (ref t) Z Y)
    (herm : ∀ r, (Q r).IsHermitian) (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    ∃ P : ℝ → Mat ι, P 0 = proj u ∧ Follows P Q ∧
      ∀ᶠ r in 𝓝 (0:ℝ), (P r * Q r).trace.re = total (herm r).eigenvalues u.card := by
  obtain ⟨B,M,b,m,hb,hm,link⟩ := selection u t Z Y gap
  rw [← eq] at link
  obtain ⟨P,p0,fp,rep⟩ := construct u B M Q hb b link
  obtain ⟨cut,sep⟩ := separate u t M gap (fun i j => (hm i j).continuousAt) m
    (link.mono fun _ hr => hr.2)
  have ne : (B 0).det ≠ 0 := by rw [b,det_one];exact one_ne_zero
  refine ⟨P,p0,fp,?_⟩
  filter_upwards [rep,sep,link,(smoothDet B hb).continuousAt.eventually_ne ne] with r eq s g inv
  have pos := isUnit_iff_ne_zero.mpr inv
  have tr : (P r).trace = (u.card:ℂ) := by
    rw [eq,trace_mul_cycle,nonsing_inv_mul _ pos,one_mul,proj,trace_diagonal]
    simp
  exact selected (Q r) (P r) (herm r) _ tr cut (by
    rw [eq]
    exact transport _ _ _ u cut pos g.1 s)

theorem principal_path (u : Finset A) (t : A → ℝ) (x y : X)
    (t0 : T x = ref t) (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    ∃ P : ℝ → Mat A, P 0 = proj u ∧ Follows P (fun r => T (line x y r)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), L (P r) (line x y r) = spectralL u.card (line x y r) := by
  exact principal_curve u t (fun r => T (line x y r)) (Z x y) (T y)
    (by rw [T_line,t0]) (fun r => hermitian _) gap

theorem intrinsic_second (a b c : ℝ) (u : Finset A) (t : A → ℝ) (x y : X)
    (t0 : T x = ref t) (gap : ∀ i ∈ u, ∀ j ∉ u, t j < t i) :
    HasDerivAt (deriv (fun r => intrinsic a b c u.card (line x y r)))
      (HW x y - 4*a*(2*N y) -
        b*(2*(Z x y * Z x y).trace.re + 4*(T x * T y).trace.re) -
        2*c*(2*(proj u * T y).trace.re + 2*∑ i, ∑ j, MovingTrace.term u t (Z x y) i j)) 0 := by
  obtain ⟨P,p0,fp,eq⟩ := principal_path u t x y t0 gap
  have l : (fun r => intrinsic a b c u.card (line x y r)) =ᶠ[𝓝 (0:ℝ)]
      (fun r => lagrange a b c (P r) (line x y r)) := by
    filter_upwards [eq] with r h
    rw [intrinsic,lagrange,h]
  exact (secondVariation a b c u t P x y fp p0 t0 gap).congr_of_eventuallyEq l.deriv

#print axioms principal_path
#print axioms intrinsic_second
end FieldHessian
