import Global.Deletion
import Affine.Endpoints
import Bound9256

/- Exact rescaling on a common natural frame. The witness P below uses
   the diagonal of the joint occupations, which suffices for Low. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
set_option maxHeartbeats 4200000
def remW (x : Space) (i : Orb) := wt (coeff x) - inc x i
def corr (x : Space) (i : Orb) := ∑ k, occ x k * joint x i k
def moment (x : Space) (i : Orb) := ∑ k, joint x i k ^ 2

theorem dil_D (x : Space) (n : ‖x‖^2=1) (i : Orb) (r : ℝ) :
    D (dil x i r) = D x+(r^2-1)*(8*occ x i-2*corr x i)+
        (r^2-1)^2*(4*occ x i^2-moment x i) := by
  have f (k : Orb) : occ (dil x i r) k ^ 2 =
      occ x k ^ 2+2*(r^2-1)*(occ x k * joint x i k)+(r^2-1)^2*joint x i k^2 := by
    rw [dil_occ,joint_sym x k i];ring
  simp only [D,dil_norm,n,f,sum_add_distrib,← mul_sum,corr,moment]
  ring

theorem rescale (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (i : Orb) (h : ℝ) (g : -1 ≤ h) :
    4*((1+h)*wt (coeff x)-h*remW x i) ≤
    3*(D x+h*(8*occ x i-2*corr x i)+h^2*(4*occ x i^2-moment x i)) := by
  have a := diag_sharp (dil_grade x hx i (Real.sqrt (1+h)))
  rw [dil_D _ n,dil_W,Real.sq_sqrt (by linarith),add_sub_cancel_left] at a
  unfold remW
  linarith only [a]

theorem removal (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1) (i : Orb) :
    2*remW x i ≤ D x-8*occ x i+2*corr x i+4*occ x i^2-moment x i := by
  have a := star_bound (dil_grade x hx i 0) (removed x i)
  rw [dil_W,dil_D _ n] at a
  unfold remW
  linarith only [a]

theorem center_cs (x : Space) (hx : grade 4 x) (tr : ∑ i, occ x i = 4)
    (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb) (H : ℝ) :
    moment x i ≥ occ x i^2 + 2*H*(corr x i-occ x i^2)-H^2*(56/27-occ x i^2)+
      (3*occ x i-H*(4-occ x i))^2/9 := by
  let c := (3*occ x i-H*(4-occ x i))/9
  let f (k : Orb) := (joint x i k-H*occ x k-c)^2
  have e : joint x i i = occ x i := by simp [joint,occ_sum]
  have z := single_le_sum (f:=f) (fun k _ => sq_nonneg _) (mem_univ i)
  have ex (k : Orb) : f k = joint x i k^2-2*H*(occ x k*joint x i k)+
      H^2*occ x k^2-2*c*joint x i k+2*H*c*occ x k+c^2 := by unfold f;ring
  conv_rhs at z =>
    simp only [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,tr,s,joint_row x hx,
      sum_const,card_univ,nsmul_eq_mul,show Fintype.card Orb = 10 from rfl]
  rw [ex,e] at z
  norm_num only [Nat.cast_ofNat] at z
  unfold c at z
  unfold moment corr
  linarith only [z]

theorem low (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb) :
    DoubleStep.Low (wt (coeff x)) (occ x i) := by
  have d : D x = 52/27 := by rw [D,n,s];norm_num
  have a := removal x hx n i
  have b := rescale x hx n i 1.55 (by norm_num)
  rw [d] at a b
  refine ⟨remW x i,corr x i,moment x i,sq_nonneg _,?_,a,?_,center_cs x hx tr s i _⟩
  · have t := incident x hx i
    rw [n] at t
    unfold remW
    linarith only [t]
  · linarith only [b]

theorem ten_axes (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
    let y := load (Cut16.move U x)
    Antitone (occ y) ∧ (∑ i, occ y i) = 4 ∧ (∑ i, occ y i ^ 2) = 56/27 ∧
    wt (coeff y) = 36*P₂ x-58/27 ∧
    (∀ i, DoubleStep.Low (wt (coeff y)) (occ y i)) ∧
    (∀ i, 2*corr y i ≤ moment y i + 56/27-16*(1-occ y i)^2/9) ∧
    (∀ i h, -1 ≤ h → 4*((1+h)*wt (coeff y)-h*remW y i) ≤
    3*(52/27+h*(8*occ y i-2*corr y i)+h^2*(4*occ y i^2-moment y i))) := by
  obtain ⟨U,hu,hx,n,ord,_,tr,s,w,_⟩ := data x unit
  let y := load (Cut16.move U x)
  have sq : (∑ i, occ y i ^ 2)=56/27 := by rw [s,p];norm_num
  refine ⟨U,hu,ord,tr,sq,by linarith only [w,p],low y hx n tr sq,fun i => ?_,fun i h g => ?_⟩
  · linarith only [center_cs y hx tr sq i 1]
  · have a := rescale y hx n i h g
    rw [show D y = 52/27 by rw [D,n,sq];norm_num] at a
    exact a

#print axioms low
#print axioms ten_axes
end CPair
