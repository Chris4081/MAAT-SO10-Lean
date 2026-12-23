import ProjectionCompatibility.Scalar
import ProjectionCompatibility.Arc
import ProjectionCompatibility.Local

/-! Composition from the row formulas to the projective angular inequality.
We require only pointwise witnesses. x, y, a need not depend continuously on t. -/
namespace PCT.Winkel
open Finset Real Set
variable {n r : ℕ}

def RowData (n r : ℕ) (u v : ℝ) : Prop :=
  ∃ (x a : Fin n → ℝ) (y : Fin r → ℝ) (z : ℝ),
    x ∈ simplex n ∧ (∀ j, y j ∈ Set.Icc (0:ℝ) 1) ∧
    z = (∏ j, y j) ∧ (∀ i, z ≤ a i) ∧ (∀ i, a i ≤ 1) ∧
    (∑ i, a i) ≤ 2*omitSum univ y ∧
    u^2 = (n:ℝ)^n * z * ∏ j, x j ∧
    v^2+(n:ℝ)^2*u^2 ≤ (n:ℝ)^n * (∑ i, a i * ∏ j ∈ univ.erase i, x j)

theorem speed_from_rows (hn : 2 ≤ n) (hr : n=2*r)
    {k u v : ℝ} (hk : k^2=(n:ℝ)^n*(1/((n-1 : ℕ):ℝ))^(n-1))
    (h : RowData n r u v) : v^2 ≤ k^2*(1-u^2) := by
  obtain ⟨x,a,y,z,hx,hy,hz,hlo,hhi,hs,hu,hv⟩ := h
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := by
    rw [hz]
    exact ⟨prod_nonneg (fun j _ => (hy j).1),
      prod_le_one (fun j _ => (hy j).1) (fun j _ => (hy j).2)⟩
  have hsum : ∑ i, a i ≤ 2+((n:ℝ)-2)*z := by
    have hc := cube univ y hy
    rw [Finset.card_univ,Fintype.card_fin,← hz] at hc
    have he : (n:ℝ) = 2*(r:ℝ) := by exact_mod_cast hr
    rw [he]
    linarith
  have hupp := row_bound x a hx hn k _ z rfl hk hz' hlo hhi hsum
  have hq := mul_le_mul_of_nonneg_left hupp (by positivity : 0 ≤ (n:ℝ)^n)
  rw [← hk] at hq
  rw [hu] at hv ⊢
  nlinarith only [hv,hq]

theorem angle_from_rows (hn : 2 ≤ n) (hr : n=2*r)
    (f d : ℝ → ℝ) {a b k : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hk : 0 ≤ k)
    (hk2 : k^2=(n:ℝ)^n*(1/((n-1 : ℕ):ℝ))^(n-1))
    (ha : f a ∈ Set.Icc (0:ℝ) 1) (hb : f b ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ t ∈ Set.Ioo a b, 0 < f t → f t < 1 →
      HasDerivAt f (d t) t ∧ RowData n r (f t) (d t)) :
    |arcsin (f b)-arcsin (f a)| ≤ k*(b-a) := by
  apply angular_abs f d hf hab hk ha hb
  intro t ht h0 h1
  obtain ⟨hder,hrow⟩ := hd t ht h0 h1
  exact ⟨hder,speed_from_rows hn hr hk2 hrow⟩

/-- For four rows the spectral pointwise bound on a,b,w suffices only
between p-values of the endpoints. q and k are the two positive scales. -/
theorem band_arc (f d : ℝ → ℝ) {l s q k : ℝ} (hf : Continuous f)
    (hls : l ≤ s) (hk : 0 ≤ k) (hk2 : k^2=248/25) (hq : 0 < q)
    (hq2 : q^2 = (248/25)*(27/16)) (h0 : 0 ≤ f l) (h1 : f s ≤ 1/10)
    (hd : ∀ t ∈ Set.Ioo l s, f l < f t → f t < f s →
      HasDerivAt f (d t) t ∧
      ∃ a b w : ℝ, 0 ≤ b ∧ b ≤ a ∧ a ≤ w ∧ f t = a*b ∧
      (d t)^2 ≤ 4*(b^2*w+a^2*(1-w)-4*(a*b)^2)) :
    arcsin (q*f s)-arcsin (q*f l) ≤ k*(s-l) := by
  apply local_arc (fun t => q*f t) (fun t => q*d t)
    (continuous_const.mul hf) hls hk (mul_nonneg hq.le h0)
  · have hq' : q ≤ 10 := by nlinarith
    nlinarith only [hq',mul_le_mul_of_nonneg_left h1 hq.le]
  intro t ht hlo hhi
  have ht1 := lt_of_mul_lt_mul_left hhi hq.le
  obtain ⟨hdr,a,b,w,hb,hba,ha,he,hv⟩ :=
    hd t ht (lt_of_mul_lt_mul_left hlo hq.le) ht1
  refine ⟨hdr.const_mul q,?_⟩
  have hh := band a b w hb hba ha (by rw [← he]; exact ht1.le.trans h1)
  rw [mul_pow,mul_pow,hk2,hq2,he]
  nlinarith only [hh,hv]
end PCT.Winkel
