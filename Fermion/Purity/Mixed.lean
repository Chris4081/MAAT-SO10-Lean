import Purity.Occupation
/-! Scalar transfer for the five grades 4,3,2,1,0 of a 4+6 splitting.
The number L keeps track of mixed odd terms. See the accompanying proof note
for the geometric origin of the input inequality. -/
noncomputable section
namespace MAAT.Fermion
set_option maxHeartbeats 2600000

theorem mixed (a h b d c W L : ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (mass : a+h+b+d+c=1) (occ : 4*a+3*h+2*b+d=8/3)
    (w : W ≤ 4*a*c + 8*b*Real.sqrt (a*c/3)+4/3*b^2 + 4*h*c+6*b*d +
      4*b*c + 4*d*Real.sqrt (b*c) + d^2 + L) :
    W+d/9+h*(1/3+b+d/2+h/4) ≤ 31/27+L ∧
    (31/27 ≤ W → L ≤ 0 → h=0 ∧ d=0 ∧ b=1/3) := by
  let A := a+3*h/4
  let C := c+h/4
  let R := W-L+h*(1/3+b+d/2+h/4)
  have pa : 0 ≤ A := by unfold A; positivity
  have pc : 0 ≤ C := by unfold C; positivity
  have f : a*c/3 ≤ A*C/3 :=
    div_le_div_of_nonneg_right (mul_le_mul (by unfold A; linarith)
      (by unfold C; linarith) hc pa) (by norm_num)
  have g : b*c ≤ b*C := mul_le_mul_of_nonneg_left (by unfold C; linarith) hb
  have z : a-c=1/3-h/2+d/2 := by linarith only [mass,occ]
  have z' := congrArg (fun t : ℝ => h*t) z
  dsimp only at z'
  have wr : R ≤ 4*A*C+8*b*Real.sqrt (A*C/3)+4/3*b^2+6*b*d+
        4*b*C+4*d*Real.sqrt (b*C)+d^2 := by
    have i := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt f) hb
    have j := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g) hd
    unfold A C at i j
    unfold R A C
    linarith only [i,j,z',w]
  have m : A+b+C+d=1 := by unfold A C; linarith only [mass]
  have t : 4*A+2*b+d=8/3 := by unfold A; linarith only [occ]
  obtain ⟨le,eq⟩ := odd_extension A b C d R pa hb pc hd m t wr
  have u : W+d/9+h*(1/3+b+d/2+h/4) ≤ 31/27+L := by
    unfold R at le
    linarith only [le]
  refine ⟨u,?_⟩
  intro hi lo
  have k : h=0 := by
    nlinarith only [hh,hi,lo,u,hd,sq_nonneg h,mul_nonneg hh hb,mul_nonneg hh hd]
  rw [k] at u
  have r : R=31/27 := by unfold R; rw [k]; linarith only [hi,u,lo,hd]
  exact ⟨k,eq r⟩

theorem mixed_on_model (x : Four) (n : N x=1) (p : p₁ x=7/54)
    (a h b d c L : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (mass : a+h+b+d+c=1) (occ : 4*a+3*h+2*b+d=top4 x) (t : top4 x=8/3)
    (w : wedgeSq x ≤ 4*a*c+8*b*Real.sqrt (a*c/3)+4/3*b^2 +4*h*c+6*b*d+
      4*b*c +4*d*Real.sqrt (b*c)+d^2+L) :
    p₂ x+d/324+h*(1/3+b+d/2+h/4)/36 ≤ 89/972+L/36 ∧
    (89/972 ≤ p₂ x → L ≤ 0 → h=0 ∧ d=0 ∧ b=1/3) := by
  obtain ⟨e,f⟩ := mixed a h b d c _ L ha hh hb hd hc mass (occ.trans t) w
  have v := (identities x n).2
  exact ⟨by linarith only [v,e,p],fun g => f (by linarith only [v,g,p])⟩

open scoped Matrix
theorem saturation_structure (x : Four) (n : N x=1) (h : 36*p₂ x = 1+20*p₁ x) :
    Orbit 1 x ∨ gamma₁ x = (1/10:ℝ) • (1 : Rotation) := by
  by_cases z : D x=0
  · exact Or.inl (zero_defect (by norm_num : (0:ℝ)<1) x (by simpa using n) z)
  right
  obtain ⟨g,hg,t,_,hd⟩ := ordered_axes x
  obtain ⟨a,b,c⟩ := change_data g hg x
  have e := (equality x n).mp h
  have q := natural_rigidity (a.trans n) hd (by rwa [b]) (by rwa [b,c])
  have f : TM (changeAxes g x) = (2/5:ℝ) • (1 : Rotation) := by
    rw [hd]
    ext i j
    by_cases ij : i=j
    · subst j; simp [q]
    · simp [Matrix.diagonal_apply_ne _ ij,Matrix.one_apply_ne ij]
  rw [change_T _ hg] at f
  have y := congrArg (fun z : Rotation => g*z*gᵀ) f
  dsimp only at y
  rw [← mul_assoc,← mul_assoc,hg,one_mul,mul_assoc,hg,mul_one,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,hg] at y
  rw [one,y,smul_smul]
  norm_num

end MAAT.Fermion
