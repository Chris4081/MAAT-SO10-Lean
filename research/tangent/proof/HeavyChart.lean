import FixedGap

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000
theorem coarse_quart (f : Input → ℝ) (h : SafeQuart f)
    (x u : Input) (nx : N x ≤ 1) (nu : N u ≤ 1)
    (norm : ∀ t : ℝ, N (line x u t) ≤ 1+t^2) (r : ℝ) (p : 0 ≤ r) (s : r ≤ 1/140) :
    |f (line x u r)-f x| ≤ 20*r := by
  obtain ⟨l,q,c,e,al,aq,ac⟩ := coeff_bounds f h x u nx nu norm
  have au : |f u| ≤ 4 := by
    rw [abs_of_nonneg (h.2 u).1]
    have z : 0 ≤ N u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [(h.2 u).2,nu,z]
  rw [e,show f x+r*l+r^2*q+r^3*c+r^4*f u-f x=r*l+r^2*q+r^3*c+r^4*f u by ring]
  have low (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (k : ℝ) (hb : |b| ≤ k) :
      |a*b| ≤ a*k := by rw [abs_mul,abs_of_nonneg ha];exact mul_le_mul_of_nonneg_left hb ha
  have small : r^2 ≤ r/140 := by nlinarith
  have k : r^3 ≤ r^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (sq_nonneg r)]
  have g : r^4 ≤ r^3 := by nlinarith only [mul_le_mul_of_nonneg_left k p]
  linarith only [abs_add_le (r*l+r^2*q+r^3*c) (r^4*f u),abs_add_le (r*l+r^2*q) (r^3*c),abs_add_le (r*l) (r^2*q),low (r^4) (by positivity) (f u) _ au,low r p l _ al, low _ (sq_nonneg r) q _ aq, low (r^3) (by positivity) c _ ac,small,k,g,p]

theorem coarse_cut (x : Input) (n : N x = 1) (m r : ℝ) (p : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/140) (e : 210*m = r^2) :
    |S x-S (heavy x m)| ≤ 20*r ∧ |W x-W (heavy x m)| ≤ 20*r := by
  let u := ((r⁻¹:ℝ):ℂ) • light x m
  have sm : N u ≤ 1 := by
    have d := discarded x m p
    have g : N u = (r⁻¹)^2 * N (light x m) := (scaling (light x m) r⁻¹).1
    rw [g,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos rp)]
    linarith only [e,d]
  have z : N (heavy x m) ≤ 1 := by
    have d : 0 ≤ N (light x m) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [n,d,lossless x m]
  have ns (t : ℝ) : N (line (heavy x m) u t) ≤ 1+t^2 := by
    unfold u
    rw [disjoint_line]
    exact add_le_add z (mul_le_of_le_one_right (sq_nonneg t) sm)
  have ex : line (heavy x m) u r = x := by
    funext i
    simp only [line,u,Pi.smul_apply,smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ rp.ne',Complex.ofReal_one,one_mul]
    unfold light heavy
    split <;> simp
  have b := coarse_quart S S_safe _ u z sm ns r rp.le l
  have c := coarse_quart W W_safe _ u z sm ns r rp.le l
  rw [ex] at b c
  exact ⟨b,c⟩

theorem scaled (z : Input) (p : 0 < N z) (m : N z ≤ 1) :
    ∃ y : Input, N y = 1 ∧ (∀ A : Finset Orb, load y A ≠ 0 ↔ load z A ≠ 0) ∧ W z ≤ W y ∧
        S z ≤ S y ∧ S y ≤ S z + 8*(1-N z) := by
  let a := (Real.sqrt (N z))⁻¹
  let y := (a:ℂ) • z
  have k : a^2*N z = 1 := by unfold a;rw [inv_pow,Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']
  have v : N z^2*a^4=1 := by rw [show N z^2*a^4=(a^2*N z)^2 by ring,k,one_pow]
  obtain ⟨nm,ss,ww⟩ := Connect.scaling z a
  have n : N y = 1 := nm.trans k
  have sp : N z^2*S y = S z := by rw [show S y = _ from ss,←mul_assoc,v,one_mul]
  have wp : N z^2*W y = W z := by rw [show W y = _ from ww,←mul_assoc,v,one_mul]
  have d : N z^2 ≤ 1 := by nlinarith only [p,m]
  have pos := (S_safe.2 y).1
  have bound := (S_safe.2 y).2
  rw [n] at bound
  refine ⟨y,n,?_,wp.symm.le.trans (mul_le_of_le_one_left (W_safe.2 y).1 d),
    sp.symm.le.trans (mul_le_of_le_one_left pos d),?_⟩
  · intro A
    have na : (a:ℂ) ≠ 0 := by
      exact_mod_cast (show a ≠ 0 from (inv_pos.mpr (Real.sqrt_pos.mpr p)).ne')
    unfold y;rw [load_smul];simp [na]
  linarith only [sp,sq_nonneg (1-N z),mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr d)]

theorem heavy_chart (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (m r : ℝ) (mp : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/20000) (e : 210*m = r) (h : maxOne x ≤ m^2) :
    ∃ f, ToPair.paired (heavy x m) f := by
  let z := heavy x m
  have d := discarded x m mp
  have eq : N z + N (light x m) = 1 := (lossless x m).trans n
  have nn := (show 0 ≤ N (light x m) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have pos : 0 < N z := by linarith only [eq,d,e,l]
  obtain ⟨y,ny,same,w,_⟩ := scaled z pos (by linarith only [eq,nn])
  have clean := cut_clean x m mp h
  have nc : ¬ Meet y 1 := by
    rintro ⟨A,B,a,v,s⟩
    exact clean ⟨A,B,(same A).mp a,(same B).mp v,s⟩
  let u := Real.sqrt r
  have up : 0 < u := Real.sqrt_pos.mpr rp
  have sq : u^2 = r := Real.sq_sqrt rp.le
  have small : u ≤ 1/140 := by nlinarith only [sq,l]
  have we := (coarse_cut x n m u mp up small (e.trans sq.symm)).2
  have zz : W x - W z ≤ 20*u := (abs_le.mp we).2
  have yy : 1 < W y := by
    have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
    linarith only [sc,b,zz,w,small]
  obtain ⟨f,hp⟩ := paired_large y ny yy nc
  exact ⟨f,fun A a => hp A ((same A).mpr a)⟩

end BasisF
#check BasisF.coarse_quart
#print axioms BasisF.coarse_quart
#check BasisF.coarse_cut
#print axioms BasisF.coarse_cut
#check BasisF.scaled
#print axioms BasisF.scaled
#check BasisF.heavy_chart
#print axioms BasisF.heavy_chart
