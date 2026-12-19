import MAATSO10.SymmetryOrigin
/-! Proposition 1 of the symmetry note. Only global squared-distance
preservation, surjectivity and invariance of the *one* parent potential
are required. The channel norm is recovered from the cubic coefficient. -/
noncomputable section
namespace MAAT.Heavy
variable {v a b l M g k : ℝ} {f : Fields → Fields}

def quadratic (v l M : ℝ) (z : Fields) := -2*l*v^2*N z.1 + M^2*N z.2/2
def cubic (v b M g : ℝ) (z : Fields) := b*v*C z.1 - M*g*dot (U z.1) z.2
def fourth (l a g k : ℝ) (z : Fields) :=
  l*N z.1^2 + a*P z.1 + g^2*N (U z.1)/2 + k*dot z.1 z.2^2/2

lemma along (t : ℝ) (z : Fields) :
    energy v a b l M g k (t • z) = l*v^4 + t^2 * quadratic v l M z +
      t^3 * cubic v b M g z + t^4 * fourth l a g k z := by
  simp only [energy,V,Prod.smul_fst,Prod.smul_snd,n_sub,N_scale,C_scale,P_scale,
    U_scale,dot_smul,dot_right,quadratic,cubic,fourth]
  rw [dot_comm z.2 (U z.1)]
  ring

lemma extract {z w : Fields}
    (h : ∀ t : ℝ, energy v a b l M g k (t • z) = energy v a b l M g k (t • w)) :
    quadratic v l M z = quadratic v l M w ∧ cubic v b M g z = cubic v b M g w := by
  simp only [along] at h
  constructor <;> linarith only [h 1,h (-1),h 2]

structure Split (v b M g : ℝ) (f : Fields → Fields) : Prop where
  onto : Function.Surjective f
  form : ∀ z w, product (f z) (f w) = product z w
  norms : ∀ z, N (f z).1 = N z.1 ∧ N (f z).2 = N z.2
  third : ∀ z, cubic v b M g (f z) = cubic v b M g z

lemma split_of_symmetry (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hk : 0 ≤ k)
    (hf : Symmetry (energy v a b l M g k) f) : Split v b M g f := by
  have h0 := origin ha hl hM hk hf
  have hr (z : Fields) : radius (f z) = radius z := by
    simpa only [h0,sub_zero] using hf.2.1 z 0
  have hp (z w : Fields) : product (f z) (f w) = product z w := by
    have hh := hf.2.1 z w
    rw [prod_sub,prod_sub,hr,hr] at hh
    linarith
  have hs (t : ℝ) (z : Fields) : f (t • z) = t • f z := by
    have he (u w : Fields) : product (t • u) w = t * product u w := by
      simp only [product,Prod.smul_fst,Prod.smul_snd,dot_smul,mul_add]
    apply prod_test
    intro w
    obtain ⟨y,rfl⟩ := hf.1 w
    rw [hp,he,he,hp]
  have hc (z : Fields) := extract (z := f z) (w := z) (v := v) (a := a) (b := b)
     (l := l) (M := M) (g := g) (k := k) (fun t => by rw [← hs,hf.2.2])
  refine ⟨hf.1,hp,?_,fun z => (hc z).2⟩
  intro z
  have hn := hr z
  have hq := (hc z).1
  unfold radius at hn
  unfold quadratic at hq
  have hx : N (f z).1 = N z.1 := by
    apply mul_left_cancel₀ (show 4*l*v^2+M^2 ≠ 0 by positivity)
    linear_combination M^2 * hn - 2 * hq
  exact ⟨hx,by linarith⟩

lemma Split.horizontal (h : Split v b M g f) (z : Fields) :
    (f (z.1,0)).1 = (f z).1 := by
  apply dot_test; intro x
  obtain ⟨w,hw⟩ := h.onto (x,0)
  have hy : w.2 = 0 := n_eq_zero (by rw [← (h.norms w).2,hw]; exact n0)
  have e := h.form (z.1,0) w
  have d := h.form z w
  rw [hw] at d e
  simp only [product,hy, dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at d e
  exact e.trans d.symm

lemma Split.intertwine (h : Split v b M g f) (hM : 0 < M) (hg : 0 < g) (z : Fields) :
    (f (0,U z.1)).2 = U (f z).1 := by
  have mix (w : Fields) : dot (U (f w).1) (f w).2 = dot (U w.1) w.2 := by
    have h₀ : (f (w.1,0)).2 = 0 := n_eq_zero ((h.norms _).2.trans n0)
    have hc := h.third (w.1,0)
    have hd := h.third w
    simp only [cubic,h.horizontal w,h₀,show ∀ x, dot x 0 = 0 from
      fun x => by simp [dot],mul_zero,sub_zero] at hc
    unfold cubic at hd
    apply mul_left_cancel₀ (show M*g ≠ 0 by positivity)
    linarith only [hd,hc]
  apply dot_test; intro y
  let w : Fields := (z.1,y)
  have hf : (f (0,U z.1)).1 = 0 := n_eq_zero ((h.norms _).1.trans n0)
  obtain ⟨p,hp⟩ := h.onto (0,y)
  have hy : p.1 = 0 := n_eq_zero (by rw [← (h.norms p).1,hp]; exact n0)
  let r : Fields := (z.1,p.2)
  have h₁ : (f r).1 = (f z).1 := (h.horizontal r).symm.trans (h.horizontal z)
  have h₂ : (f r).2 = y := by
    apply dot_test
    intro q
    obtain ⟨s,hs⟩ := h.onto (0,q)
    have ht : s.1 = 0 := n_eq_zero (by rw [← (h.norms s).1,hs]; exact n0)
    have hr := h.form r s
    have hu := h.form p s
    rw [hs] at hr; rw [hs,hp] at hu
    simp only [product,ht,dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add] at hr hu
    exact hr.trans hu.symm
  have e := h.form (0,U z.1) p
  have m := mix r
  rw [h₁,h₂] at m
  rw [hp] at e
  simp only [product,hf,show ∀ x, dot 0 x = 0 from fun x => by simp [dot],zero_add] at e
  exact e.trans m.symm

theorem no_go (ha : 0 < a) (hl : 0 < l) (hM : 0 < M) (hg : 0 < g) (hk : 0 ≤ k)
    (hf : Symmetry (energy v a b l M g k) f) (δ : ℝ) :
    Symmetry (shifted v a b l M g k δ) f := by
  have h := split_of_symmetry ha hl hM hk hf
  refine ⟨hf.1,hf.2.1,fun z => ?_⟩
  rw [shifted,shifted,hf.2.2,← h.intertwine hM hg,(h.norms _).2]

theorem genuine_detuning (v a b l M g k : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ z, energy v a b l M g k z < shifted v a b l M g k δ z := by
  refine ⟨(XC 1 1,0),?_⟩
  exact lt_add_of_pos_right _ (half_pos (mul_pos hd nontrivial_U))

theorem determinant_gap (g : ℝ) (hM : 0 < M) {δ : ℝ} (hd : 0 < δ) :
    0 < M^2 * (g^2+δ) - (M*g)^2 := by
  nlinarith only [mul_pos (pow_pos hM 2) hd]

end MAAT.Heavy
