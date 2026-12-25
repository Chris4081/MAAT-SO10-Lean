import Attack91.Obstruction
import Dual89.Envelope

/-! A family of obstructions to a proof from two separate scalar tests.
    Nothing here asserts that a common input can realize those data. -/
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

namespace Control

def moments (L : ℝ) : Prop :=
  ∃ a b c : ℝ, a ≤ 1 ∧ c ≤ b ∧ b ≤ a ∧ 0 ≤ c ∧
    4*a = L ∧ 4*a+4*b+2*c=4 ∧ 4*a^2+4*b^2+2*c^2=56/27

theorem spectra (L : ℝ) (lo : 2.62 ≤ L) (hi : L ≤ 8/3) : moments L := by
  let d := Real.sqrt ((56/27-L^2/4-(4-L)^2/6)/12)
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  have s : d^2 = (56/27-L^2/4-(4-L)^2/6)/12 := by
    apply Real.sq_sqrt
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo),hi]
  have du : d ≤ 0.06 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [s,lo,sq_nonneg (L-2.62)]
  refine ⟨L/4,(4-L)/6+d,(4-L)/6-2*d,?_⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by ring,by ring,by linarith only [s]⟩

theorem axis : Common (Real.sqrt 12/3) 0 := by
  refine ⟨1/3,_,_,1,0,0,0,by norm_num,le_rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  all_goals norm_num
  have a : Real.sqrt (1/3) = Real.sqrt 12/6 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num),div_pow,Real.sq_sqrt (by norm_num)];norm_num
  have b : Real.sqrt 3 = Real.sqrt 12/2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num),div_pow,Real.sq_sqrt (by norm_num)];norm_num
  norm_num at a
  linarith only [a,b]

def candidate (L : ℝ) := (6-L)^2/12 + (3-L)*(L-2)

theorem scalar (L : ℝ) (lo : 2.62 ≤ L) (hi : L ≤ 8/3) :
    Attack91.separate (candidate L) L := by
  let r := Real.sqrt 12
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rr : r^2 = 12 := Real.sq_sqrt (by norm_num)
  have lp : 0 ≤ L-2 := by linarith
  have cp : 0 ≤ 3-L := by linarith
  have sy := Real.sq_sqrt (mul_nonneg cp lp)
  have ms : (r*(6-L)/12)^2 = (6-L)^2/12 := by
    rw [div_pow,mul_pow,rr]; ring
  refine ⟨r*(6-L)/12,0,Real.sqrt ((3-L)*(L-2)),
    (by have u : 0 ≤ 6-L := by linarith
        positivity),le_rfl,Real.sqrt_nonneg _,?_,?_⟩
  · refine ⟨3*((L-2)/4),0,3-L,0,(L-2)/4,0,0,r/3,0,r*((L-2)/4),0,0,0,0,
      by positivity,le_rfl,cp,le_rfl,by positivity,le_rfl,le_rfl,le_rfl,by ring,by ring,
      axis,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [mul_pow,rr];exact le_of_eq (by ring)
    all_goals first | norm_num;done | exact le_of_eq (by ring)
  · rw [sy,ms]
    unfold candidate
    refine ⟨by ring,?_,?_,?_⟩
    all_goals linarith only [lo,sq_nonneg (L-8/3)]

theorem obstruction (L : ℝ) (lo : 2.62 ≤ L) (hi : L < 8/3) :
    moments L ∧ Attack91.separate (candidate L) L ∧
    89 < 58+27*candidate L ∧ candidate L < Dual89.cap L := by
  refine ⟨spectra L lo hi.le,scalar L lo hi.le,?_,?_⟩
  · unfold candidate
    linarith only [mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr lo),hi]
  · unfold candidate Dual89.cap
    linarith only [pow_pos (sub_pos.mpr hi) 2]

theorem obstruction90 :
    moments 2.62 ∧ Attack91.separate (candidate 2.62) 2.62 ∧
      90 < 58+27*candidate 2.62 ∧ 58+27*candidate 2.62 < 90.7 :=
  ⟨spectra _ le_rfl (by norm_num),scalar _ le_rfl (by norm_num),
    by norm_num [candidate],by norm_num [candidate]⟩

end Control
end Dual89
#print axioms Dual89.Control.obstruction
#print axioms Dual89.Control.obstruction90
