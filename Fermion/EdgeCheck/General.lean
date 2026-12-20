import EdgeCheck.Rows
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def nearZ (X : Four) : Prop :=
  3.999216*en (core X)*N (C X)^2 ≤ 3*br (oct0 (C X)) (core X)^2

lemma isosplit {a b M x y R T : ℝ} (hm : 0 < M) (tr : R ≤ 2*T)
    (hx : 3*x^2 ≤ 4*M*a*b) (hy : 3*y^2 ≤ 4*M*b*a)
    (sum : a+b=R) (high : 4*M*R^2-16*M*(T-R/2)^2 ≤ 3*(x+y)^2) :
    a ≤ T ∧ b ≤ T := by
  have sq : 4*R^2-16*(T-R/2)^2 ≤ 16*a*b := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hx,hy,high,sq_nonneg (x-y)]
  rw [← sum] at sq tr
  constructor
  · by_contra! h
    linarith only [sq,mul_pos (sub_pos.mpr h) (show 0 < T-b by linarith only [tr,h])]
  · by_contra! h
    linarith only [sq,mul_pos (sub_pos.mpr h) (show 0 < T-a by linarith only [tr,h])]

theorem balance_general (X : Four) (hm : 0 < en (core X)) {D : ℝ} (t : N (C X) ≤ 2*D)
    (h : 4*en (core X)*N (C X)^2-16*en (core X)*(D-N (C X)/2)^2 ≤ 3*br (oct0 (C X)) (core X)^2)
    {v : Coeff} {i : Axis} (hi : innerRow v i) :
    en (rowTake v i (eat (C X) full)) ≤ rn v i*D ∧
    en (rowTake v i (amp0 (C X))) ≤ rn v i*D := by
  obtain ⟨w,hw,iw,ew,nw⟩ := core_dual X
  let x := eat (C X) full
  let y := amp0 (C X)
  have f : en (rowPut v i x)=en (rowTake v i y) := dual_row _ _ _
  have g : en (rowPut v i y)=en (rowTake v i x) := by
    have q := row_pyth v i x
    have r := row_pyth v i y
    rw [f,show en x=N (C X) from dual4_norm _] at q
    rw [show en y=N (C X) from amp_norm _] at r
    linarith only [q,r]
  have z : kill w (kill w x)=0 := kill2 X hw iw
  have comm := (commuteInner hw iw hi x).2
  have d : kill w (kill w (rowTake v i x))=0 := by
    rw [← comm,← (commuteInner hw iw hi _).2,z];simp [rowTake]
  have e : kill w (kill w (rowPut v i x))=0 := by
    rw [← killPut,← killPut,z];simp [rowPut]
  have m : rowTake v i (make w x)=make w (rowTake v i x) := by
    have a (k : Space) : br (rowTake v i (make w x)) k=br (make w (rowTake v i x)) k := by
      rw [row_adj,br_flip,dual_pair,← killPut,← row_adj,br_flip,dual_pair]
    apply sub_eq_zero.mp
    apply vanishes
    rw [en,br_sub,a,sub_self]
  have ta : rn v i*N (C X) ≤ 2*(rn v i*D) := by
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ rn v i from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply isosplit (x:=br (rowTake v i (make w x)) (rowTake v i y))
    (y:=br (rowPut v i (make w x)) (rowPut v i y)) hm ta
  · rw [m]
    have a := gain hw iw _ d
    rw [nw] at a
    linarith only [br_cs (make w (rowTake v i x)) (rowTake v i y),
      mul_le_mul_of_nonneg_right a (en_pos (rowTake v i y))]
  · rw [(commuteInner hw iw hi _).1]
    have a := gain hw iw _ e
    have b := br_cs (make w (rowPut v i x)) (rowPut v i y)
    rw [nw,f] at a
    rw [g] at b
    linarith only [b,mul_le_mul_of_nonneg_right a (en_pos (rowTake v i x))]
  · rw [← f,row_pyth,show en x=N (C X) from dual4_norm _]
  · rw [row_energy,show make w x=eat (C X) (core X) by rw [← ew,eat_make]]
    rw [oct_br] at h
    unfold y
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (rn v i))]

theorem inner_balance (X : Four) (hm : 0 < en (core X)) (h : nearZ X)
    {v : Coeff} {i : Axis} (hi : innerRow v i) :
    en (rowTake v i (eat (C X) full)) ≤ 0.507*(rn v i*N (C X)) ∧
    en (rowTake v i (amp0 (C X))) ≤ 0.507*(rn v i*N (C X)) := by
  have r := balance_general X hm (D:=0.507*N (C X)) (by linarith only [nn (C X)])
    (by unfold nearZ at h;linarith only [h]) hi
  constructor <;> linarith only [r.1,r.2]

end MAAT.Fock.Cap.AB
