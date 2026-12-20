import Coupled.Row
import Coupled.CF
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


abbrev A (X : Four) := Cut.block X 4
abbrev B (X : Four) := Cut.block X 3
abbrev C (X : Four) := Cut.block X 2
abbrev F (X : Four) := Cut.block X 1
abbrev E (X : Four) := Cut.block X 0
def ax (X : Four) := br (mix (E X) (A X)) (core X)
def bf (X : Four) := br (mix (B X) (F X)) (core X)
def be (X : Four) := br (mix (E X) (B X)) (band X)
def cfv (X : Four) := br (mix (F X) (C X)) (band X)

lemma band_eq (X : Four) :
    band X = mix (E X) (B X) + mix (F X) (C X) := by
  funext s
  unfold band
  split
  · rename_i h
    have hm (i j : ℕ) (u : i+j ≠ 3) := mix_layer X i j s (by omega)
    have ho (i : ℕ) (u : i+i ≠ 3) := oct_layer X i s (by omega)
    conv_lhs => rw [fields X]
    simp only [oct_add,mix_add,Pi.add_apply,hm 0 1 (by decide),hm 0 2 (by decide),
      hm 0 4 (by decide),hm 1 3 (by decide),hm 1 4 (by decide),hm 2 3 (by decide),
      hm 2 4 (by decide),hm 3 4 (by decide),ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),
      ho 3 (by decide),ho 4 (by decide),add_zero,zero_add]
    exact add_comm _ _
  · rename_i h
    rw [Pi.add_apply,mix_layer X 0 3 s h,mix_layer X 1 2 s h,zero_add]

lemma band_add (X : Four) : be X + cfv X = Z X := by
  rw [be,cfv,← br_add,← band_eq,Z,en]

lemma projection_pair (X Y : Four) (v : Space) :
    br (mix X Y) v = 2*br (eat Y v) (amp0 X) := by
  rw [mix_br,swap X,two_mul]

/-- M h and M(b-h) are represented before division by M. -/
theorem complementary (X : Four) :
    ∃ P D : Space, en P = N (A X)*en (core X) ∧ en D ≤ N (B X)*Z X ∧
      ax X = 2*br P (amp0 (E X)) ∧ be X = 2*br D (amp0 (E X)) ∧
      ∃ g l : ℝ, 0 ≤ g ∧ 0 ≤ l ∧ g+l = N (B X)*en (core X) ∧
      (bf X)^2 ≤ 4*N (F X)*g ∧ br D P ^2 ≤ Z X * N (A X)*l := by
  obtain ⟨w,hw,iw,ew,nw⟩ := core_dual X
  obtain ⟨v,hv,cv,ev,nv⟩ := band_dual X
  let α := eat (A X) full
  let β := eat (B X) full
  refine ⟨eat (A X) (core X),eat (B X) (band X),?_,?_,projection_pair _ _ _,
    projection_pair _ _ _,en (make w β),∑ i, en (rowPut w i β),en_pos _,
    Finset.sum_nonneg fun _ _ => en_pos _,?_,?_,?_⟩
  · rw [← ew,eat_make,make_top X hw iw,nw,mul_comm,ew];rfl
  · rw [← ev,eat_make,← nv,mul_comm]
    exact row_bound X hv cv
  · rw [commutator hw,kill3 X hw iw,show en 0=0 from br_zero _,zero_add,
      nw,dual4_norm,mul_comm]
  · rw [bf,mix_comm,projection_pair,← ew,eat_make,mul_pow]
    have c := br_cs (make w β) (amp0 (F X))
    rw [amp_norm] at c
    change 2^2*br (make w β) (amp0 (F X))^2 ≤ _
    linarith only [c]
  · rw [← ev,← ew,eat_make,eat_make]
    have h := cross_complement hw iw hv cv α β (top_put X)
    rw [nv,show en α=N (A X) from dual4_norm _] at h
    exact h

end MAAT.Fock.Cap.AB
