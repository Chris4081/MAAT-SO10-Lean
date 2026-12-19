import MAATSO10.ElevenNext

/-! The retuned scalar data still fail a weighted joint test retaining the
three sector masses. This obstruction uses the joint data, not just H. -/
noncomputable section
namespace MAAT.Fock.Tail
set_option maxHeartbeats 3200000

lemma budget {a b c d n : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : n = a+b+c+d) (hh : b+2*c+3*d = 0.193*n) (hb : 0.0875*n ≤ b) :
    0.65*(4*a*b)+1.52*(4*a*c)+2.7*(4*a*d)+
      (1+25/13-1.5)*(4/3*b^2)+1.5*(9/5*(b+1.8*c)^2)+0.35^2*n^2 ≤
        0.699*n^2 := by
  let e := b-0.0875*n
  have he : 0 ≤ e := sub_nonneg.mpr hb
  have ha : a = n-b-c-d := by linarith only [ht]
  have h1 : b = e+0.0875*n := by unfold e; ring
  have h2 : n = (e+2*c+3*d)*2000/211 := by unfold e; linarith only [hh]
  rw [ha,h1,h2]
  linarith only [sq_nonneg e,sq_nonneg c,sq_nonneg d,
    mul_nonneg he hc,mul_nonneg he hd,mul_nonneg hc hd]

theorem retuned_cap {X : Four} (hn : 0 < N X) (hh : H X = 0.193*N X)
    (hl : L X - 6*wedgeSq X = 0.35*(N X)^2) : wedgeSq X ≤ 0.699*(N X)^2 := by
  obtain ⟨_,hb,hc,hd⟩ := bounds X
  have hm : 0.35*(N X)^2 ≤ m X 1 :=
    hl ▸ (joint X (by linarith only [hn,hh])).1
  have small : 0.0875*N X ≤ b X := by
    apply le_of_mul_le_mul_left _ hn
    have h : a X ≤ N X := by linarith only [total X,hb,hc,hd]
    linarith only [hm,one X,mul_le_mul_of_nonneg_right h hb]
  have cap := budget hc hd (total X) ((tail X).symm.trans hh) small
  linarith only [weight X,count X,hl,one X,two X,three X,pairs X,cap,
    young X (j:=2) (by decide) 0.52 (by norm_num),
    young X (j:=3) (by decide) 1 (by norm_num),
    rest_bound X (v:=1.8) (by norm_num)]

theorem retuned_impossible {X : Four} (hn : N X = MAAT.Cone.Further.n)
    (hh : H X = MAAT.Cone.Retuned.H) (hl : L X = MAAT.Cone.Retuned.L)
    (hw : wedgeSq X = MAAT.Cone.Further.W₁) : False := by
  obtain ⟨h,l,_⟩ := MAAT.Cone.Retuned.passes
  have cap := retuned_cap (X:=X) (by rw [hn]; norm_num [MAAT.Cone.Further.n])
    (by rw [hn,hh,h]) (by rw [hl,l,hw,hn]; unfold MAAT.Cone.Further.W₁; ring)
  rw [hw,hn] at cap
  norm_num [MAAT.Cone.Further.W₁,MAAT.Cone.Further.n] at cap

end MAAT.Fock.Tail
