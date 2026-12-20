import Upper96.Global
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def O (X : Four) := massAt X 3 + massAt X 1
def band (X : Four) : Space := fun s => if deg s = 3 then oct0 X s else 0
def Z (X : Four) := en (band X)

lemma penalty (p b d y : ℝ) (pb : 0 ≤ b) (pd : 0 ≤ d)
    (hy : y^2 ≤ 4*b*d) (_hp : p ≤ 3) (hk : 12 ≤ (3-p)*(5-p)) :
    12*y^2 ≤ ((3-p)*b+(5-p)*d)^2 := by
  linarith only [hy,sq_nonneg ((3-p)*b-(5-p)*d),
    mul_le_mul_of_nonneg_right hk (mul_nonneg pb pd)]

theorem optimal_weights (p a b c d f x y z : ℝ)
    (hp : p ≤ 3) (hk : 12 ≤ (3-p)*(5-p))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hx : x^2 ≤ 4*a*f) (hy : y^2 ≤ 4*b*d) (hz : 3*z^2 ≤ 4*c^2) :
    12*(x+y+z)^2 ≤ (2*a+6*f+((3-p)*b+(5-p)*d)+4*c)^2 := by
  have x1 : 12*x^2 ≤ (2*a+6*f)^2 := by
    change x^2 ≤ 4*a*f at hx
    linarith only [hx,sq_nonneg (2*a-6*f)]
  have y1 := penalty p b d y hb hd hy hp hk
  have z1 : 12*z^2 ≤ (4*c)^2 := by change 3*z^2 ≤ 4*c^2 at hz; linarith only [hz]
  let k := Real.sqrt 12
  have k2 : k^2=12 := Real.sq_sqrt (by norm_num)
  have lin (r s : ℝ) (h : 0 ≤ s) (h2 : 12*r^2 ≤ s^2) : |k*r| ≤ s := by
    apply le_of_sq_le_sq _ h
    rwa [sq_abs,mul_pow,k2]
  have i := abs_le.mp (lin x (2*a+6*f) (by linarith only [ha,hf]) x1)
  have j := abs_le.mp (lin y ((3-p)*b+(5-p)*d) (add_nonneg (mul_nonneg (by linarith only [hp]) hb)
    (mul_nonneg (by linarith only [hp]) hd)) y1)
  have r := abs_le.mp (lin z (4*c) (by linarith only [hc]) z1)
  have ge : 0 ≤ 2*a+6*f+((3-p)*b+(5-p)*d)+4*c-k*(x+y+z) := by linarith only [i,j,r]
  have le : 0 ≤ 2*a+6*f+((3-p)*b+(5-p)*d)+4*c+k*(x+y+z) := by linarith only [i,j,r]
  linarith only [mul_nonneg ge le,congrArg (fun t : ℝ => t*(x+y+z)^2) k2]

theorem weighted (X : Four) (n : N X = 1) (p : ℝ)
    (hp : p ≤ 3) (hk : 12 ≤ (3-p)*(5-p)) :
    12*en (core X) ≤ (6-Cut.H X-p*O X)^2 := by
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := components X
  obtain ⟨m,u,_,l⟩ := totals X
  have sum : 6-Cut.H X-p*O X = 2*massAt X 4+6*massAt X 0+
      ((3-p)*massAt X 3+(5-p)*massAt X 1)+4*massAt X 2 := by
    unfold O
    linarith only [n,m,u,l]
  rw [e,sum]
  exact optimal_weights _ _ _ _ _ _ _ _ _ hp hk (nn _) (nn _) (nn _) (nn _) (nn _) hx hy hz

lemma optimal_penalty (p : ℝ) (h : p ≤ 3) :
    12 ≤ (3-p)*(5-p) ↔ p ≤ 4-Real.sqrt 13 := by
  have k := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have g := Real.sqrt_nonneg 13
  constructor
  · intro l
    by_contra! e
    linarith only [l,k,mul_pos (sub_pos.mpr e) (show 0 < 4-p+Real.sqrt 13 by linarith)]
  · intro l
    linarith only [k,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 4-p+Real.sqrt 13 by linarith)]

def parityScale (X : Four) (r : ℝ) :=
  Cut.block X 0 + r • Cut.block X 1 + Cut.block X 2 + r • Cut.block X 3 + Cut.block X 4

lemma parity_mass (X : Four) (r : ℝ) :
    N (parityScale X r) = N X + (r^2-1)*O X := by
  simp only [parityScale,O,massAt,← amp_norm,amp_plus,amp_times,en,br,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,amp_block]
  have h := limit s
  interval_cases k : deg s <;> simp_all only [ite_true,ite_false,reduceCtorEq,mul_zero] <;> norm_num <;> ring

lemma band_scale (X : Four) (r : ℝ) : band (parityScale X r) = r • band X := by
  funext s
  simp only [band,Pi.smul_apply,smul_eq_mul]
  split
  · rename_i h
    have hm (i j : ℕ) (e : i+j ≠ 3) := mix_layer X i j s (by omega)
    have ho (i : ℕ) (e : i+i ≠ 3) := oct_layer X i s (by omega)
    conv_rhs => rw [fields X]
    simp only [parityScale,oct_add,mix_add,mix_times,mixed_right,oct_times,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,hm 0 1 (by decide),hm 0 2 (by decide),hm 0 4 (by decide),
      hm 1 3 (by decide),hm 1 4 (by decide),hm 2 3 (by decide),hm 2 4 (by decide),
      hm 3 4 (by decide),ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),
      ho 3 (by decide),ho 4 (by decide)]
    ring
  · rw [mul_zero]

theorem band_cap (X : Four) (n : N X=1) (s : ℝ) (hs : 0 ≤ s) :
    5*s*Z X ≤ 9*(1+(s-1)*O X)^2 := by
  let r := Real.sqrt s
  have b : en (band (parityScale X r)) ≤ wedgeSq (parityScale X r) := by
    rw [← oct_norm]
    unfold en br
    apply Finset.sum_le_sum
    intro t _
    unfold band
    split <;> simp [mul_self_nonneg]
  have a := b.trans (uniform_square _)
  rw [band_scale,en_smul,parity_mass,n,show r^2=s from Real.sq_sqrt hs] at a
  unfold Z
  linarith only [a]

theorem overlap (X : Four) :
    2*(wedgeSq X-en (core X)) = Z X +
      (en (put 6 (oct0 X)) + en (put 7 (oct0 X)) + en (put 8 (oct0 X)) + en (put 9 (oct0 X))) := by
  have e (i : Axis) : en (put i (oct0 X)) = ∑ s, (if i ∈ s then 0 else oct0 X s)*oct0 X s := by
    rw [en,coadj]
    simp only [br,take_put_at]
  rw [← oct_norm,e,e,e,e,Z]
  simp only [en,br,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : deg s < 2
  · simp [band,core,small_oct X s h]
  by_cases a : (6:Axis) ∈ s <;> by_cases b : (7:Axis) ∈ s <;>
    by_cases c : (8:Axis) ∈ s <;> by_cases d : (9:Axis) ∈ s <;>
    norm_num [deg,hit,a,b,c,d] at h <;> norm_num [band,core,deg,hit,a,b,c,d] <;> ring

end MAAT.Fock.Cap
