import Purity.Stationarity
import MAATSO10.Fermion
import Paper89
noncomputable section
namespace MAAT.Fermion
open MAAT.Fock MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
abbrev p₁ (x : Four) := purity (gamma₁ x)
abbrev p₂ (x : Four) := purity (gamma₂ x)
lemma identities (x : Four) (n : N x = 1) :
    D x = 4-16*p₁ x ∧ wedgeSq x = 2-32*p₁ x+36*p₂ x := by
  have a : D x = 4-16*p₁ x := by rw [D,n,show 16*p₁ x = _ from (purities x).1]; ring
  have h := defect x
  rw [n,a] at h
  exact ⟨a,by unfold p₁ p₂ at *; linarith⟩

lemma scalar_order {a b u v : ℝ} (hu : 0 ≤ u) (uu : u ≤ 1/4) (hv : 0 ≤ v)
    (vv : v ≤ 1/4) (f : b=a+(2-5*a)*u) (g : a=b+(2-5*b)*v) : b ≤ a := by
  by_contra! h
  have l : 0 < 2-5*a := by
    by_contra! l; linarith only [mul_nonpos_of_nonpos_of_nonneg l hu,f,h]
  have k : 0 < 5*b-2 := by
    by_contra! k; linarith only [mul_nonpos_of_nonpos_of_nonneg k hv,g,h]
  linarith only [mul_nonneg l.le (sub_nonneg.mpr uu),mul_nonneg k.le (sub_nonneg.mpr vv),f,g,h]

theorem natural_rigidity {x : Four} {t : Axis → ℝ} (hn : N x = 1)
    (hd : TM x = Matrix.diagonal t) (hD : D x ≠ 0) (e : 4*wedgeSq x = 3*D x) :
    ∀ j, t j = 2/5 := by
  have ht (i : Axis) : T x i i = t i := by
    change TM x i i = _
    rw [hd,Matrix.diagonal_apply_eq]
  have ds := (diagonal_defect hd).2
  rw [hn] at ds
  have eq (i : Axis) : en (portion x i) = 6*t i*(1-t i) := by
    apply eq_on_sum (f:=fun a => en (portion x a)) (g:=fun a => 6*t a*(1-t a))
    · intro a
      simpa only [ht,hn] using incident x a
    · simp only [portion_mass,mul_assoc,← Finset.mul_sum]
      linarith only [e,ds]
  have frac : ∃ i, 0 < t i ∧ t i < 1 := by
    by_contra! bad
    apply hD
    rw [ds]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := diagonal_bounds hd k
    rw [hn] at h
    rcases h.1.eq_or_lt with a|a
    · rw [← a,zero_mul]
    · rw [le_antisymm h.2 (bad k a)]; norm_num
  obtain ⟨i,lo,hi⟩ := frac
  have rel (a b : Axis) (h : b ≠ a) (l : 0 < t a) (u : t a < 1) :
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/4 ∧ t b = t a + (2-5*t a)*z := by
    simpa only [ht] using relation x a b h hn (by rwa [ht]) (by rwa [ht]) (by rw [ht,eq])
  have same (j : Axis) : t j = t i := by
    by_cases h : j=i
    · rw [h]
    obtain ⟨u,hu,uu,f⟩ := rel i j h lo hi
    have lj : 0 < t j := by
      linarith only [f,lo,hu,hi,mul_nonneg lo.le (sub_nonneg.mpr uu),
        mul_nonneg (sub_nonneg.mpr hi.le) hu]
    have hj : t j < 1 := by
      linarith only [f,hi,hu,lo,mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr uu),
        mul_nonneg lo.le hu]
    obtain ⟨v,hv,vv,g⟩ := rel j i (Ne.symm h) lj hj
    exact le_antisymm (scalar_order hu uu hv vv f g) (scalar_order hv vv hu uu g f)
  have trace := (diagonal_defect hd).1
  rw [hn,Finset.sum_congr rfl (fun j _ => same j),Finset.sum_const,
      Finset.card_univ,show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at trace
  intro j
  rw [same]
  norm_num at trace
  linarith only [trace]

theorem endpoints {x : Four} (hn : N x = 1) (he : 36*p₂ x = 1+20*p₁ x) :
    (p₁ x = 1/4 ∧ p₂ x = 1/6) ∨ (p₁ x = 1/10 ∧ p₂ x = 1/12) := by
  obtain ⟨d,w⟩ := identities x hn
  have h := (Paper89.transfer _ _ _ _ d w).2.mpr he
  by_cases hz : D x = 0
  · left; constructor <;> linarith only [hz,d,he]
  obtain ⟨g,hg,t,_,hd⟩ := ordered_axes x
  obtain ⟨a,b,c⟩ := change_data g hg x
  have q := natural_rigidity (a.trans hn) hd (by rwa [b]) (by rwa [b,c])
  have ds := (diagonal_defect hd).2
  simp only [a,b,hn,q,Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 10 by rfl,
    nsmul_eq_mul] at ds
  norm_num at ds
  right; constructor <;> linarith only [ds,d,he]

theorem interior {x : Four} (hn : N x = 1) (l : 1/10 < p₁ x) (h : p₁ x < 1/4) :
    36*p₂ x < 1+20*p₁ x := by
  apply lt_of_le_of_ne (bound x hn)
  intro eq
  rcases endpoints hn eq with a|a <;> linarith only [a.1,h,l]

end MAAT.Fermion
