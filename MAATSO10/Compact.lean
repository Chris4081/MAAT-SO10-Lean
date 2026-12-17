import MAATSO10.Orbit
import MAATSO10.Exterior
noncomputable section
namespace MAAT

theorem cmp_sq {a b : Axis} (h : a ≠ b) : cmp a b ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [cmp,h]
  · simp [cmp,h,not_lt_of_ge h.le]

lemma coord_bound (x : Four) (s : Blade) : (x s)^2 ≤ 24 * N x := by
  obtain ⟨s,hs⟩ := s
  obtain ⟨a,b,c,d,p,q,r,u,w,z,t⟩ := Finset.card_eq_four.mp hs
  subst s
  have he : (Q x (a,b) (c,d))^2 = (x ⟨{a,b,c,d},hs⟩)^2 := by
    simp only [Q,e,pick,dif_pos hs,mul_pow,← Int.cast_pow,sgn4,cmp_sq p,cmp_sq q,
      cmp_sq r,cmp_sq u,cmp_sq w,cmp_sq z,one_mul,Int.cast_one]
  rw [← he,N,mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)]
  have k := Finset.single_le_sum (f := fun j => (Q x (a,b) j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ (c,d))
  exact k.trans (Finset.single_le_sum (f := fun i => ∑ j, (Q x i j)^2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ (a,b)))

def base (v a l : ℝ) (x : Four) := l*(N x-v^2)^2+a*P x

theorem continuous_base (v a l : ℝ) : Continuous (base v a l) :=
  (continuous_const.mul ((((smoothN 1).continuous).sub continuous_const).pow 2)).add
    (continuous_const.mul (smoothP 1).continuous)

theorem compact_base {v a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (p : ∀ X, 0 ≤ P X) : IsCompact {x | base v a l x ≤ 1} := by
  let R := Real.sqrt (24*(v^2+Real.sqrt (1/l)))
  apply (isCompact_Icc (a := fun _ : Blade => -R) (b := fun _ => R)).of_isClosed_subset
    (isClosed_le (continuous_base v a l) continuous_const)
  intro x hx
  change l*(N x-v^2)^2+a*P x ≤ 1 at hx
  have hy : (N x-v^2)^2 ≤ 1/l := by
    rw [le_div_iff₀ hl]
    linarith only [hx,mul_nonneg ha.le (p x)]
  have hz := Real.le_sqrt_of_sq_le hy
  have bound : ∀ s, |x s| ≤ R := by
    intro s
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [coord_bound x s,hz]
  exact ⟨fun s => (abs_le.mp (bound s)).1, fun s => (abs_le.mp (bound s)).2⟩

open Filter Topology
def LocalOrbit (v a b l : ℝ) :=
  ∀ x, Orbit v x → ∀ᶠ y in 𝓝 x, 0 ≤ V v a b l y

def ZeroDefect (v : ℝ) :=
  ∀ x, N x = v^2 → D x = 0 → Orbit v x

theorem base_pos_off {v a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (bound : ∀ X, wedgeSq X ≤ D X) (zd : ZeroDefect v)
    {x : Four} (hx : ¬ Orbit v x) : 0 < base v a l x := by
  have dp := (exterior_iff x).mpr (bound x)
  have dn := D_nonneg x
  have pn := dn.trans dp
  unfold base
  by_contra! h
  have hr : (N x-v^2)^2 = 0 := by
    by_contra hn
    linarith only [h,mul_nonneg ha.le pn,mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))]
  have hd : D x = 0 := by
    by_contra hn
    have dd := lt_of_le_of_ne dn (Ne.symm hn)
    linarith only [h,mul_pos ha (lt_of_lt_of_le dd dp),mul_nonneg hl.le (sq_nonneg (N x-v^2))]
  exact hx (zd x (sub_eq_zero.mp (sq_eq_zero_iff.mp hr)) hd)

theorem positive_gap {v a b l : ℝ} (h : Conditions v a b l)
    (bound : ∀ X, wedgeSq X ≤ D X) (zd : ZeroDefect v) (loc : LocalOrbit v a b l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, V v a b l x < 0 → δ ≤ base v a l x := by
  let L := closure {x | V v a b l x < 0}
  let U := {x | base v a l x ≤ 1} ∩ L
  have hc : IsCompact U := (compact_base (v := v) h.2.1 h.2.2.1
    (fun x => (D_nonneg x).trans ((exterior_iff x).mpr (bound x)))).inter_right isClosed_closure
  have hn : ∀ x ∈ L, ¬ Orbit v x := by
    intro x hx ho
    exact (mem_closure_iff_frequently.mp hx) ((loc x ho).mono fun _ ht => not_lt.mpr ht)
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ne (continuous_base v a l).continuousOn
    refine ⟨base v a l x, base_pos_off h.2.1 h.2.2.1 bound zd (hn x hx.2), ?_⟩
    intro y hy
    by_cases hle : base v a l y ≤ 1
    · exact hm (show y ∈ U from ⟨hle,subset_closure hy⟩)
    · exact le_trans hx.1 (le_of_not_ge hle)
  · refine ⟨1,one_pos,?_⟩
    intro y hy
    by_contra! hlt
    exact ne ⟨y,hlt.le,subset_closure hy⟩
end MAAT
