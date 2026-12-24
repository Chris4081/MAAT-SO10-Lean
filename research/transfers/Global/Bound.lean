import Global.Reduce
import Global.Product
import Global.Occupied
import Global.Angular
import Global.Mixed

/- The addendum's unrestricted ten-orbital bound. No assumption on
   pairing, sector masses, equality, stationarity or occupation gaps. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
set_option maxHeartbeats 3200000

theorem product_defect {w : Form} (hw : Alt w) {z : Space} (hz : grade 3 z)
    {i : Orb} (e : take i z=0) (v : ∀ j, w i j = 0) : ProductDefect w z :=
  product_of_mixed hw hz e (angular_pos hz) (mixed_upper hw z hz)
    (occupied hw (down2 w hz) (kill_missing w e) v)
    (angular (occupied_grade w (down2 w hz)) hz)

theorem high (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27) (i : Orb) :
    DoubleStep.High (wt (coeff x)) (occ x i) := by
  apply high_of_defect x hx unit tr s i
  apply product_defect (alt_test x i) (down hx i) (i:=i)
  · ext t : 1
    simp [take_at]
  · intro j
    simp [test]

theorem natural_bound (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) : wt (coeff x) < 32/25 :=
  upper_only x hx unit o tr s diag (high x hx unit tr s 0)

theorem ten_orbitals (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    P₂ x < 1157/12150 ∧ 972*P₂ x < 92.56 := by
  obtain ⟨U,_,hx,n,o,_,tr,s,w,diag⟩ := data x unit
  have full := natural_bound _ hx n o tr (by rw [s,p];norm_num) diag
  constructor <;> linarith only [full,w,p]

#print axioms product_defect
#print axioms high
#print axioms natural_bound
#print axioms ten_orbitals
end CPair
