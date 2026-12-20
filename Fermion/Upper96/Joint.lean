import Upper96.Improved
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def Uo (X : Four) := 1.5*massAt X 3 + 2.5*massAt X 1
def pushed (X : Four) (r : ℝ) :=
  r • Cut.block X 0 + (r*r) • Cut.block X 1 + Cut.block X 2 + r • Cut.block X 3

lemma pushed_mass (X : Four) (r : ℝ) (hr : r^2=2) :
    N (pushed X r) = 2*N X - Cut.H X/2 + Uo X := by
  obtain ⟨nm,nu,_,l⟩ := totals X
  rw [nm,nu,l]
  have aux : N (pushed X r) = 2*massAt X 0 + 4*massAt X 1 + massAt X 2 + 2*massAt X 3 := by
    simp only [pushed,massAt,← amp_norm,amp_plus,amp_times,en,br,Finset.mul_sum,
    ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,amp_block]
    have h := limit s
    interval_cases k : deg s <;> norm_num [k] <;> ring_nf <;> norm_num [hr,show r^4=4 by rw [show r^4=(r^2)^2 by ring,hr];norm_num] <;> ring
  rw [aux,Uo]; ring

lemma band_push (X : Four) (r : ℝ) : band (pushed X r) = (r*r) • band X := by
  funext s
  simp only [band,Pi.smul_apply,smul_eq_mul]
  split
  · rename_i h
    have hm (i j : ℕ) (e : i+j ≠ 3) := mix_layer X i j s (by omega)
    have ho (i : ℕ) (e : i+i ≠ 3) := oct_layer X i s (by omega)
    conv_rhs => rw [fields X]
    simp only [pushed,oct_add,mix_add,mix_times,mixed_right,oct_times,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,hm 0 1 (by decide),hm 0 2 (by decide),hm 0 4 (by decide),
      hm 1 3 (by decide),hm 1 4 (by decide),hm 2 3 (by decide),hm 2 4 (by decide),
      hm 3 4 (by decide),ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),
      ho 3 (by decide),ho 4 (by decide)]
    ring
  · rw [mul_zero]

theorem pushed_bound (X : Four) (n : N X=1) :
    20*Z X ≤ 9*(2-Cut.H X/2 + Uo X)^2 := by
  let r := Real.sqrt 2
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have b : en (band (pushed X r)) ≤ wedgeSq (pushed X r) := by
    rw [← oct_norm]
    unfold en br
    apply Finset.sum_le_sum
    intro t _
    unfold band
    split <;> simp [mul_self_nonneg]
  have a := b.trans (uniform_square _)
  rw [band_push,en_smul,pushed_mass X r hr,n,← pow_two,hr,mul_one] at a
  unfold Z
  linarith only [a]

theorem fixed_weights (a b c d f x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hx : x^2 ≤ 4*a*f) (hy : y^2 ≤ 4*b*d) (hz : 3*z^2 ≤ 4*c^2) :
    12*(x+y+z)^2 ≤ (2*a+6*f+(2.685*b+4.475*d)+4*c)^2 := by
  have x1 : 12*x^2 ≤ (2*a+6*f)^2 := by
    change x^2 ≤ 4*a*f at hx
    linarith only [hx,sq_nonneg (2*a-6*f)]
  have y1 : 12*y^2 ≤ (2.685*b+4.475*d)^2 := by
    linarith only [hy,sq_nonneg (2.685*b-4.475*d),mul_nonneg hb hd]
  have z1 : 12*z^2 ≤ (4*c)^2 := by change 3*z^2 ≤ 4*c^2 at hz; linarith only [hz]
  let k := Real.sqrt 12
  have k2 : k^2=12 := Real.sq_sqrt (by norm_num)
  have lin (r s : ℝ) (h : 0 ≤ s) (h2 : 12*r^2 ≤ s^2) : |k*r| ≤ s := by
    apply le_of_sq_le_sq _ h
    rwa [sq_abs,mul_pow,k2]
  have i := abs_le.mp (lin x (2*a+6*f) (by linarith only [ha,hf]) x1)
  have j := abs_le.mp (lin y (2.685*b+4.475*d) (add_nonneg (mul_nonneg (by norm_num) hb)
    (mul_nonneg (by norm_num) hd)) y1)
  have r := abs_le.mp (lin z (4*c) (by linarith only [hc]) z1)
  have ge : 0 ≤ 2*a+6*f+(2.685*b+4.475*d)+4*c-k*(x+y+z) := by linarith only [i,j,r]
  have le : 0 ≤ 2*a+6*f+(2.685*b+4.475*d)+4*c+k*(x+y+z) := by linarith only [i,j,r]
  linarith only [mul_nonneg ge le,congrArg (fun t : ℝ => t*(x+y+z)^2) k2]

theorem joint_weights (X : Four) (n : N X = 1) :
    12*en (core X) ≤ (6-Cut.H X-0.21*Uo X)^2 := by
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := components X
  obtain ⟨m,u,_,l⟩ := totals X
  have sum : 6-Cut.H X-0.21*Uo X = 2*massAt X 4+6*massAt X 0+
      (2.685*massAt X 3+4.475*massAt X 1)+4*massAt X 2 := by
    unfold Uo
    linarith only [n,m,u,l]
  rw [e,sum]
  exact fixed_weights _ _ _ _ _ _ _ _ (nn _) (nn _) (nn _) (nn _) (nn _) hx hy hz

end MAAT.Fock.Cap
