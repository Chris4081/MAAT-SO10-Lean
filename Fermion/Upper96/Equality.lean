import Upper96.Sharp

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Fermion MAAT.Sample MAAT.Fock.Cut MAAT.Fock.Tail MAAT.Fock.Rigidity
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem upper_entry (i : Axis) (hi : checkT HighG i i = 72) : T witness i i = 2/3 := by
  let r := 1/Real.sqrt 18
  let x := integerForm Highf
  have sr : r^2=1/18 := by unfold r; rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]
  have hm : mask i (r • amp0 x)=r • mask i (amp0 x) := by
    funext s
    by_cases h : i ∈ s <;> simp [mask,h]
  change T (r • x) i i = _
  rw [one_mass,amp_times,hm,br_smul,br_flip,br_smul,br_flip,← one_mass,← mul_assoc,← pow_two,sr]
  rw [show x=integerForm Highf from rfl,evalT Highq Highg,hi]
  norm_num

theorem sharp (p : ℝ) :
    N witness=1 ∧ p₁ witness=7/54 ∧ p₂ witness=89/972 ∧ wedgeSq witness=31/27 ∧
    O witness=0 ∧ Z witness=0 ∧ en (core witness)=25/27 ∧
    wedgeSq witness = (6-Cut.H witness-p*O witness)^2/12 +
     ((1-T witness 6 6)^2+(1-T witness 7 7)^2+(1-T witness 8 8)^2+(1-T witness 9 9)^2)/2 +
     18/5*O witness*(1-O witness) := by
  obtain ⟨n,a,b,w⟩ := example_data
  have u := upper_entry 6 (by decide +kernel)
  have v := upper_entry 7 (by decide +kernel)
  have i := upper_entry 8 (by decide +kernel)
  have j := upper_entry 9 (by decide +kernel)
  have z : Z witness=0 := by
    have l := adaptive_band witness n
    rw [no_odd] at l
    exact le_antisymm (by linarith only [l]) (en_pos _)
  have m := sector witness n
  have k := adaptive_upper witness n
  rw [Cut.H,u,v,i,j] at m
  rw [w,z,u,v,i,j] at k
  refine ⟨n,a,b,w,no_odd,z,by linarith only [m,k],?_⟩
  rw [w,Cut.H,no_odd,u,v,i,j]
  ring

end MAAT.Fock.Cap
