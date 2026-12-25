import TChord

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

theorem fee_cap {q d e w b r : ℝ} (hd : 0 < d) (cap : d ≤ 0.1)
    (fr : r = q+d*b+d^2*e) (bad : -8 ≤ r)
    (we : 9*w - 14.6 ≤ e) (hw : w ≤ 1.8)
    (cub : q + 2*b + 4*e ≤ 43.75) : r-q ≤ 5.644 - 1.8*w := by
  have g : b + (2+d)*e ≤ 27.24 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2-d by linarith)
    linarith only [fr,bad,cub,cap]
  have z : 0 ≤ 56.44-18*w := by linarith
  linarith only [fr,mul_le_mul_of_nonneg_left g hd.le,mul_le_mul_of_nonneg_left we hd.le,
    mul_le_mul_of_nonneg_right cap z]

theorem bootstrap {d r l q c m : ℝ} (hd : 0 < d) (cap : d ≤ 0.1)
    (bound : q ≤ -16 + 4*d^2 + 6561/256*l^2)
    (bad : -8 ≤ r) (hi : r ≤ 6)
    (hp : l/d ≤ 3.9) (hn : -(l/d) ≤ c + 0.113*(r+8))
    (cp : 3.9 ≤ c) (cm : c ≤ 4.38)
    (bm : r-q ≤ m) (ok : 6561/25600*c^2 + m < 7.96) : False := by
  let z := r+8
  have a : 0 ≤ z := by unfold z;linarith
  have yl : (l/d)^2 ≤ (c+0.113*z)^2 := by
    refine sq_le_sq' (by unfold z; linarith) (by linarith)
  have ys : (c+0.113*z)^2 ≤ c^2+1.2*z := by
    have e : 0 ≤ z*(1.2-0.113*(2*c+0.113*z)) :=
      mul_nonneg a (by unfold z;linarith)
    linarith only [e]
  have l2 : l^2 ≤ 0.01*(c^2+1.2*z) := by
    have yy := mul_le_mul (show d^2 ≤ 0.01 by linarith only [pow_le_pow_left₀ hd.le cap 2])
      (yl.trans ys) (sq_nonneg _) (by norm_num)
    rw [← mul_pow,mul_div_cancel₀ _ hd.ne'] at yy
    exact yy
  unfold z at l2
  linarith only [pow_le_pow_left₀ hd.le cap 2,l2,bound,bad,bm,ok]

theorem near (h : Entries) (u : Input) (d : ℝ) (hd : 0 < d) (cap : d ≤ 0.1)
    (n : N u = 1) (nor : Normal u)
    (rad : (∑ i, inner ℝ (starState i) (u i)) = -d/2)
    (close : N (line starState u d) = 1) (eq : level (line starState u d) = 0) :
    energy (line starState u d) < -8*d^2 := by
  let r := energy (line starState u d)/d^2
  have val : energy (line starState u d) = d^2*r := (mul_div_cancel₀ _ (pow_pos hd 2).ne').symm
  have bound : Q u ≤ -16 + 4*d^2 + 6561/256*(A₁ u)^2 := by
    have est := normal_estimate h u nor
    rw [margin16,radialSq,rad,n] at est
    linarith
  obtain ⟨b,en,_⟩ := energy_poly u
  obtain ⟨cb,ct⟩ := cubic_cap u b d hd cap (chord_norm u n hd close) en
  have fr : r = Q u+d*b+d^2*energy u := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    linarith only [val,en d]
  have eh := (uniform u).2.1
  rw [n] at eh
  have lim : r-Q u ≤ 3.51 := by
    linarith only [fr,mul_le_mul_of_nonneg_left cb hd.le,
      mul_le_mul_of_nonneg_left eh (sq_nonneg d),cap,pow_le_pow_left₀ hd.le cap 2]
  have hi : r ≤ 6 := by
    linarith only [bound,lim,(chord_control u n hd cap close eq).1,pow_le_pow_left₀ hd.le cap 2]
  by_contra! no
  have bad : -8 ≤ r := by
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    linarith only [val,no]
  obtain ⟨hp,hn⟩ := scale u d r hd cap n close eq val bad
  have hw := w9 u n
  have we : 9*W u - 14.6 ≤ energy u := by
    unfold energy;rw [n];linarith only [(norm_range u n).1]
  have corr := fee_cap hd cap fr bad we hw ct
  by_cases a : W u ≤ 1.5
  · exact bootstrap (c:=4.08) hd cap bound bad hi hp (by linarith) (by norm_num) (by norm_num)
      lim (by norm_num)
  by_cases b' : W u ≤ 1.7
  · exact bootstrap (c:=4.28) (m:=2.944) hd cap bound bad hi hp (by linarith) (by norm_num)
      (by norm_num) (by linarith) (by norm_num)
  exact bootstrap (c:=4.38) (m:=2.584) hd cap bound bad hi hp (by linarith) (by norm_num)
    (by norm_num) (by linarith) (by norm_num)

end FT
#check FT.fee_cap
#print axioms FT.fee_cap
#check FT.bootstrap
#print axioms FT.bootstrap
#check FT.near
#print axioms FT.near
