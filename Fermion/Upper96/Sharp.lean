import Upper96.Improved
import Upper96.Candidate

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion MAAT.Sample MAAT.Fock.Cut MAAT.Fock.Tail MAAT.Fock.Rigidity
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem adaptive_band (X : Four) (n : N X=1) :
    5*Z X ≤ 36*O X*(1-O X) := by
  obtain ⟨f,g,_,_⟩ := totals X
  have oh (i : ℕ) : 0 ≤ massAt X i := MAAT.Heavy.nn _
  have o : 0 ≤ O X := add_nonneg (oh 3) (oh 1)
  have hi : O X ≤ 1 := by unfold O; linarith only [n,f,g,oh 0,oh 2,oh 4]
  rcases o.eq_or_lt with h|h
  · have all (s : ℝ) (hs : 0 ≤ s) : 5*s*Z X ≤ 9 := by
      simpa only [← h,mul_zero,add_zero,one_pow,mul_one] using band_cap X n s hs
    rw [← h,mul_zero,zero_mul]
    by_contra! h1
    have hh : 0 < Z X := by linarith only [h1]
    have bad := all (2/Z X) (by positivity)
    field_simp at bad
    linarith
  rcases hi.eq_or_lt with u|u
  · have all (s : ℝ) (hs : 0 ≤ s) : 5*s*Z X ≤ 9*s^2 := by
      simpa only [u,mul_one,add_sub_cancel] using band_cap X n s hs
    rw [u]; norm_num
    by_contra! h1
    have hz : 0 < Z X := by linarith only [h1]
    linarith only [all (Z X/2) (by positivity),sq_pos_of_pos hz]
  have z := band_cap X n ((1-O X)/O X) (div_nonneg (sub_nonneg.mpr hi) o)
  have e : 1+((1-O X)/O X-1)*O X = 2*(1-O X) := by field_simp; ring
  rw [e] at z
  apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
  field_simp at z
  linarith only [z]

theorem envelope (X : Four) (n : N X=1) (p : ℝ)
    (hp : p ≤ 3) (hk : 12 ≤ (3-p)*(5-p)) :
    wedgeSq X ≤ (6-Cut.H X-p*O X)^2/12 +
     ((1-T X 6 6)^2+(1-T X 7 7)^2+(1-T X 8 8)^2+(1-T X 9 9)^2)/2 +
     18/5*O X*(1-O X) := by
  linarith only [weighted X n p hp hk,adaptive_upper X n,adaptive_band X n]

def witness : Four := (1/Real.sqrt 18) • integerForm Highf

lemma high_odd (s : Face) (h : deg s = 1 ∨ deg s = 3) :
    Highf (∑ i ∈ s, wt i) = 0 := by
  have sum : ∑ i ∈ s, wt i = ∑ i : Axis, hit i s * wt i := by
    conv_rhs => simp only [hit,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    simp
  rw [sum]
  simp only [Axis,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have bit (i : Axis) : hit i s ≤ 1 := by unfold hit; split <;> decide
  unfold deg at h
  have bound : ∀ j : Fin 10, hit j s ≤ 1 := bit
  have t := bound 0
  have u := bound 1
  have v := bound 2
  have w := bound 3
  have a := bound 4
  have b := bound 5
  have c := bound 6
  have d := bound 7
  have e := bound 8
  have f := bound 9
  change Highf (hit 0 s * 1 + (hit 1 s * 2 + (hit 2 s * 4 + (hit 3 s * 8 +
    (hit 4 s * 16 + (hit 5 s * 32 + (hit 6 s * 64 + (hit 7 s * 128 +
    (hit 8 s * 256 + hit 9 s * 512))))))))) = 0
  have no (k : ℕ) (u : k ≠ 15) (v : k ≠ 51) (w : k ≠ 195) (x : k ≠ 771)
      (y : k ≠ 60) (z : k ≠ 204) (aa : k ≠ 780) (bb : k ≠ 240)
      (cc : k ≠ 816) (dd : k ≠ 960) : Highf k=0 := by
    simp [Highf,u,v,w,x,y,z,aa,bb,cc,dd]
  apply no <;> omega

lemma no_odd : O witness = 0 := by
  have z (i : ℕ) (h : i=1 ∨ i=3) : Cut.block witness i=0 := by
    funext s
    unfold Cut.block
    split
    · rename_i hi
      have k := high_odd s.val (by rwa [hi])
      simp [witness,integerForm,k]
    · rfl
  have nz : N 0=0 := by simp
  rw [O,massAt,massAt,z 3 (by decide),z 1 (by decide),nz,zero_add]

lemma example_data : N witness=1 ∧ p₁ witness=7/54 ∧ p₂ witness=89/972 ∧ wedgeSq witness=31/27 := by
  let x := integerForm Highf
  let r := 1/Real.sqrt 18
  have sr : r^2=1/18 := by unfold r; rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]
  have d := Highdata
  simp only [data4,Prod.mk.injEq] at d
  have n : N x = 18 := d.1
  have D0 : D x = 624 := d.2.1
  have P0 : P x = 876 := d.2.2.1
  have q : wedgeSq x = 372 := by linarith only [exterior_identity x,D0,P0]
  have n1 : N witness=1 := by change N (r • x)=1; rw [N_scale,n,sr];norm_num
  have w : wedgeSq witness=31/27 := by
    change wedgeSq (r • x)=_
    rw [← oct_norm,oct_times,en_smul,oct_norm,q,← pow_two,sr];norm_num
  have k : P witness=876/324 := by
    change P (r • x)=_
    rw [P_scale,P0,show r^4=(r^2)^2 by ring,sr];norm_num
  obtain ⟨l,m⟩ := identities witness n1
  exact ⟨n1,by linarith only [l,exterior_identity witness,k,w],
    by linarith only [l,m,exterior_identity witness,k,w],w⟩

end MAAT.Fock.Cap
