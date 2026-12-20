import FourthCheck.Slice
import Fourth
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma two_products {v : Coeff} (hv : skew v) (x g : Space)
    (kx : kill v (kill v x)=0) (kg : kill v (kill v g)=0)
    {B : ℝ} (g1 : 2*en g ≤ 3*B) (g0 : en (kill v g) ≤ norm2 v*B)
    (a t : ℝ) (ha : 1 ≤ a) :
    2*a*t*(2*br x g)*norm2 v ≤
      2*a*norm2 v*en x-2*(a-1)*en (kill v x)+a*(1+2*a)*t^2*norm2 v*B := by
  have z : kill v (kill v (x-t • g)) = 0 := by rw [kadd,kadd,kx,kg,smul_zero,sub_zero]
  have b := kbound hv z
  rw [kadd,expand_en,expand_en] at b
  have p := en_pos (kill v x-(a*t) • kill v g)
  rw [expand_en] at p
  have A : 0 ≤ a := by linarith
  have H := norm2_nn v
  linarith only [mul_le_mul_of_nonneg_left b A,p,
    mul_le_mul_of_nonneg_left g1 (show 0 ≤ a*t^2*norm2 v by positivity),
    mul_le_mul_of_nonneg_left g0 (show 0 ≤ (a-1)*a*t^2 from
      mul_nonneg (mul_nonneg (by linarith) A) (sq_nonneg t))]

lemma scalar_line {a M c B k w z : ℝ} (ha : 1 ≤ a) (_hm : 0<M) (hc : 0≤c) (hb : 0<B)
    (mid : 3*z^2 ≤ c*(3*M*c+k))
    (h : ∀ t : ℝ, 2*a*t*w*M ≤ 2*a*M*c-2*(a-1)*k+a*(1+2*a)*t^2*M*B) :
    a*M*c*w^2 ≤ 2*(1+2*a)*((4*a-3)*M*c^2-3*(a-1)*z^2)*B := by
  have ap : 0<a := by linarith
  have r := h (w/((1+2*a)*B))
  have cp : 0<1+2*a := by positivity
  field_simp at r
  linarith only [mul_le_mul_of_nonneg_left r hc,
    mul_le_mul_of_nonneg_left mid (show 0 ≤ (1+2*a)*(a-1)*B from
      mul_nonneg (mul_nonneg cp.le (by linarith)) hb.le)]

theorem joint_curve (X : Four) (a : ℝ) (ha : 1 ≤ a)
    (hm : 0 < en (core X)) (hb : 0 < N (F X)*Z X) :
    a*en (core X)*N (C X)*(cfv X)^2 ≤
     2*(1+2*a)*((4*a-3)*en (core X)*N (C X)^2-
     3*(a-1)*br (oct0 (C X)) (core X)^2)*(N (F X)*Z X) := by
  obtain ⟨v,hv,iv,ev,nv⟩ := core_dual X
  obtain ⟨u,hu,cu,eu,nu⟩ := band_dual X
  let x := eat (C X) full
  let g := kill u (amp0 (F X))
  have hw : cfv X=2*br x g := by
    rw [cfv,projection_pair,← eu,eat_make,dual_pair,br_flip]
  have hx : en x=N (C X) := dual4_norm _
  obtain ⟨kg,g0⟩ := project_g hv iv hu cu X
  have g1 := riesz X hu cu
  rw [nu] at g1
  apply scalar_line (k:=en (kill v x)) ha hm (nn _) hb
  · have c := br_cs (make v x) (amp0 (C X))
    rw [show make v x=eat (C X) (core X) by rw [← ev,eat_make],amp_norm] at c
    have d := commutator hv x
    have k := six_cost iv x
    rw [nv,hx,show make v x=eat (C X) (core X) by rw [← ev,eat_make]] at d
    rw [oct_br]
    linarith only [c,mul_le_mul_of_nonneg_right k (nn (C X)),
      congrArg (fun r : ℝ => r*N (C X)) d]
  · intro t
    rw [hw]
    have q := two_products hv x g (kill2 X hv iv) kg
      (B:=N (F X)*Z X) (by unfold g; linarith only [g1]) (by rw [nu] at g0;rw [mul_comm (N (F X))]; exact g0) a t ha
    rw [hx,nv] at q
    exact q

theorem ellipse (X : Four) (m z : ℝ) (mm : m^2=en (core X))
    (ez : z*m=br (oct0 (C X)) (core X)) (hm : 0 < en (core X)) :
    N (C X)*(cfv X)^2 ≤ (25*N (C X)^2-15*z^2)*(N (F X)*Z X) := by
  rcases (mul_nonneg (nn (F X)) (en_pos (band X))).eq_or_lt with q|q
  · change 0=N (F X)*Z X at q
    have d := cf_test X X
    change (cfv X)^2 ≤ 6*N (C X)*N (F X)*Z X at d
    rw [mul_assoc,← q,mul_zero] at d
    rw [← q,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (nn _) d
  have j := joint_curve X 2 (by norm_num) hm q
  rw [← ez,mul_pow,mm] at j
  apply le_of_mul_le_mul_left _ hm
  linarith only [j]

theorem direct_filter (X : Four) (m z : ℝ) (mm : m^2=en (core X))
    (ez : z*m=br (oct0 (C X)) (core X)) (hm : 0<en (core X))
    (hc : 0<N (C X)) (hz : 1.143*N (C X) ≤ |z|) :
    (cfv X)^2 ≤ 5.404*N (C X)*N (F X)*Z X := by
  have j := ellipse X m z mm ez hm
  have h := pow_le_pow_left₀ (by positivity) hz 2
  rw [sq_abs] at h
  have b : 0 ≤ N (F X)*Z X := mul_nonneg (nn _) (en_pos _)
  apply le_of_mul_le_mul_left _ hc
  linarith only [j,mul_le_mul_of_nonneg_right h b,mul_nonneg (sq_nonneg (N (C X))) b]

end MAAT.Fock.Cap.AB
