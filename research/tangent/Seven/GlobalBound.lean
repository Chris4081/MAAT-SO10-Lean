import Seven.GlobalCuts
import Seven.GlobalProjection
import Seven.GlobalMLower
import Seven.GlobalMMix0
import Seven.GlobalMMix1
import Attack90.Strict

/- Recalculated and adapted from the earlier 90.7 certificate. -/
noncomputable section
namespace Seven
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9600000
set_option maxRecDepth 20000

theorem jointGlobal (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 1.21104 ≤ wt (coeff x)) :
    2.5745 ≤ FourCut.occupation x ∧
    (FourCut.occupation x ≤ 2.59710 →
      3.1835 ≤ FourCut.occupation x + 0.44*(occ x 0+occ x 1)) := by
  have jf := globalFloor x hx unit tr s 9 hw
  have five := New91.top5 x hx unit (1.21104) 2.93202 hw
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨am,_⟩ := globalExtremes _ _ _ hw (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  have tm := globalTriple x hx unit hw
  have tail : 0.187 ≤ occ x 8 + occ x 9 := by
    linarith only [globalFloor x hx unit tr s 8 hw,jf]
  have sep := New90.second x hx unit (by linarith only [hw]) (by linarith only [am]) tail
  obtain ⟨n,p,nt,nn,c⟩ := last_pair x hx unit o diag
  have v0 := globalCut0 _ _ _ _ hw nn c
  have v1 := globalCut1 _ _ _ _ hw nn c
  have v2 := globalCut2 _ _ _ _ hw nn c
  have v3 := globalCut3 _ _ _ _ hw nn c
  have v4 := globalCut4 _ _ _ _ hw nn c
  have v5 := globalCut5 _ _ _ _ hw nn c
  rw [ten] at tr s
  have l : FourCut.occupation x = occ x 0+occ x 1+occ x 2+occ x 3 := by
    simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    rfl
  rw [l]
  have h0 := sub_nonneg.mpr (o (show (0:Orb) ≤ 1 by decide))
  have h1 := sub_nonneg.mpr (o (show (1:Orb) ≤ 2 by decide))
  have h2 := sub_nonneg.mpr (o (show (2:Orb) ≤ 3 by decide))
  have h3 := sub_nonneg.mpr (o (show (3:Orb) ≤ 4 by decide))
  have h4 := sub_nonneg.mpr (o (show (4:Orb) ≤ 5 by decide))
  have h5 := sub_nonneg.mpr (o (show (5:Orb) ≤ 6 by decide))
  have h6 := sub_nonneg.mpr (o (show (6:Orb) ≤ 7 by decide))
  have h7 := sub_nonneg.mpr (o (show (7:Orb) ≤ 8 by decide))
  have h8 := sub_nonneg.mpr (o (show (8:Orb) ≤ 9 by decide))
  have h9 : 0 ≤ 0.73360 - occ x 0 := by linarith only [am]
  have h10 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 + 2.0379 := by linarith only [tm]
  have h12 : 0 ≤ occ x 7 + occ x 9 - 0.36150 := by linarith only [v0,nt]
  have h13 : 0 ≤ occ x 7 + 57*occ x 9/50 - 0.38551 := by linarith only [v1,nt]
  have h14 : 0 ≤ occ x 7 + 13*occ x 9/10 - 0.41022 := by linarith only [v2,nt]
  have h15 : 0 ≤ occ x 7 + 8*occ x 9/5 - 0.45053 := by linarith only [v3,nt]
  have h16 : 0 ≤ occ x 7 + 19*occ x 9/10 - 0.48513 := by linarith only [v4,nt]
  have h17 : 0 ≤ occ x 7 + 21*occ x 9/10 - 0.50593 := by linarith only [v5,nt]
  have h18 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 - occ x 4 + 2.93202 := by linarith only [five]
  have h19 : 0 ≤ -23*occ x 0/20 + occ x 8 + occ x 9 + 293/500 := by linarith only [sep]
  have h20 : 0 ≤ occ x 9 - 0.09364 := by linarith only [jf]
  have h21 : 0 ≤ 2/5 - occ x 9 := by linarith only [tr,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  have pre : 2.5745 ≤ occ x 0+occ x 1+occ x 2+occ x 3 := by
    by_contra! bad
    have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 5149/2000 := by linarith only [bad]
    apply (not_lt.mpr s.ge)
    exact globalMLower _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h17 h18 h19 h20 h21
  refine ⟨pre,?_⟩
  intro small
  by_contra! bad
  have h11 : 0 ≤ -occ x 0 - occ x 1 - occ x 2 - occ x 3 + 2.59710 := by linarith only [small]
  have h22 : 0 ≤ -36*occ x 0/25 - 36*occ x 1/25 - occ x 2 - occ x 3 + 6367/2000 := by linarith only [bad]
  have j0 : occ x 9 ≤ 0.255 := by linarith only [tr,pre,h4,h5,h6,h7,h8]
  have t0 : occ x 7 ≤ 0.347 := by linarith only [tr,pre,h4,h5,h6,h8,jf]
  have f0 : occ x 5 ≤ 0.400 := by linarith only [tr,pre,h4,h6,h8,h12]
  have a := nested_pair x hx unit o diag
  have q2 := sub_nonneg.mpr (hw.trans (Spec91.nested2 _ _ _ _ (sq_nonneg _) j0 t0 f0 a))
  apply (not_lt.mpr s.ge)
  rcases le_total (occ x 9) (103/1000) with le | le
  · exact globalMMix0 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h14 h17 h18 h19 (sub_nonneg.mpr le) h22 q2
  · exact globalMMix1 _ _ _ _ _ _ _ _ _ _ tr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 h15 h16 h17 h18 h19 (sub_nonneg.mpr le) (by linarith only [j0]) h22 q2

open Attack91 Paper16

theorem naturalTight (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) : wt (coeff x) < 1.21104 := by
  by_contra! h
  obtain ⟨lo,cond⟩ := jointGlobal x hx unit o tr s diag h
  have hi : FourCut.occupation x ≤ 2.59710 := by
    by_contra! b
    exact (not_lt.mpr h) (globalHigh x hx unit b.le)
  exact (not_lt.mpr h) (globalContrast x hx unit lo hi (cond hi))

theorem wedgeTight (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    Geom16.W (load x) < 1.21104 := by
  obtain ⟨U,_,hx,n,_,o,tr,s,w,diag,_⟩ := frame x unit
  rw [←w]
  exact naturalTight _ hx n o tr (by rw [s,p]; norm_num) diag

theorem unrestrictedTight (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 90.69808 := by
  rw [Attack91.score x unit p]
  linarith only [wedgeTight x unit p]

theorem realTight (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 90.69808 :=
  unrestrictedTight _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

theorem fockTight (y : Space) (hy : grade 4 y) (unit : ‖y‖^2 = 1)
    (p : p₁ (tensor y) = 7/54) :
    Geom16.W y < 1.21104 ∧ p₂ (tensor y) < (90.69808)/972 := by
  obtain ⟨x,rfl⟩ := load_surj y hy
  have n := (load_norm x).symm.trans unit
  refine ⟨wedgeTight x n p,?_⟩
  change P₂ x < (90.69808)/972
  linarith only [unrestrictedTight x n p]

theorem maximumTight :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89/972 ≤ m ∧ m < (90.69808)/972 := by
  obtain ⟨v,u,p,q,_⟩ := PairLift.attained89
  have hv : v ∈ PairLift.fields := ⟨u,p⟩
  have c : Continuous P₂ := PairLift.continuous_purity 2
  obtain ⟨x,hx,maximal⟩ := PairLift.compact.exists_isMaxOn ⟨v,hv⟩ c.continuousOn
  refine ⟨P₂ x,⟨⟨x,hx.1,hx.2,rfl⟩,?_⟩,?_,?_⟩
  · rintro y ⟨z,uz,pz,rfl⟩
    exact maximal (show z ∈ PairLift.fields from ⟨uz,pz⟩)
  · exact q ▸ (show P₂ v ≤ P₂ x from maximal hv)
  · linarith only [unrestrictedTight x hx.1 hx.2]

open scoped ComplexOrder

theorem tensorTight (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : p₁ ψ = 7/54) :
    wedgeSq ψ < 1.21104 ∧ p₂ ψ < (90.69808)/972 := by
  have n : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
    exact unit
  have q : P₁ (compress ψ) = 7/54 := by
    rw [P₁,tensor_compress ψ alt,p]
  have z := unrestrictedTight (compress ψ) n q
  rw [P₂,tensor_compress ψ alt] at z
  constructor <;> linarith only [z,Purity16.score alt unit p]

theorem tracesTight (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : (gamma ψ 1 * gamma ψ 1).trace = (7/54 : ℂ)) :
    (gamma ψ 1).PosSemidef ∧ (gamma ψ 2).PosSemidef ∧
    (gamma ψ 1).trace = 1 ∧ (gamma ψ 2).trace = 1 ∧
    (∑ i, ∑ j, ‖gamma ψ 2 i j‖^2) < (90.69808)/972 := by
  have u : p₁ ψ = 7/54 := by
    unfold p₁ purity
    rw [p];norm_num
  have v := (tensorTight ψ alt unit u).2
  unfold p₂ purity at v
  rw [trace_hs,Complex.ofReal_re] at v
  exact ⟨positive_density ψ 1,positive_density ψ 2,trace_one unit 1,trace_one unit 2,v⟩

theorem tensorMaximumTight :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} m ∧ 89/972 ≤ m ∧ m < (90.69808)/972 := by
  obtain ⟨m,hm,lo,hi⟩ := maximumTight
  obtain ⟨x,n,p,q⟩ := hm.1
  refine ⟨m,⟨⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,q⟩,?_⟩,lo,hi⟩
  rintro z ⟨ψ,h,u,s,t⟩
  apply hm.2
  refine ⟨compress ψ,?_,?_,?_⟩
  · rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ h]
    exact u
  · rw [P₁,tensor_compress ψ h,s]
  · rw [P₂,tensor_compress ψ h,t]

end Seven
#check Seven.jointGlobal
#print axioms Seven.jointGlobal
#check Seven.naturalTight
#print axioms Seven.naturalTight
#check Seven.wedgeTight
#print axioms Seven.wedgeTight
#check Seven.unrestrictedTight
#print axioms Seven.unrestrictedTight
#check Seven.realTight
#print axioms Seven.realTight
#check Seven.fockTight
#print axioms Seven.fockTight
#check Seven.maximumTight
#print axioms Seven.maximumTight
#check Seven.tensorTight
#print axioms Seven.tensorTight
#check Seven.tracesTight
#print axioms Seven.tracesTight
#check Seven.tensorMaximumTight
#print axioms Seven.tensorMaximumTight
