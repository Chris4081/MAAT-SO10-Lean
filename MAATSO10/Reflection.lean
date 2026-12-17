import MAATSO10.Invariant
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

def sgnAxis (i : Axis) : ℝ := if i=9 then -1 else 1
def S9 : Rotation := Matrix.diagonal sgnAxis

theorem S9_sq : S9*S9ᵀ = 1 := by
  rw [S9,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  have h : (fun i => sgnAxis i * sgnAxis i) = fun _ => 1 := by
    funext i; simp [sgnAxis]; split <;> norm_num
  rw [h]; rfl

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def orientation (A : Matrix ι ι ℝ) := A.det
lemma orientation_mul (A B : Matrix ι ι ℝ) :
    orientation (A*B) = orientation A * orientation B := Matrix.det_mul _ _
lemma orientation_diag (d : ι → ℝ) :
    orientation (Matrix.diagonal d) = ∏ i, d i := Matrix.det_diagonal
lemma orientation_sq (A : Matrix ι ι ℝ) (h : A*Aᵀ = 1) :
    orientation A ^ 2 = 1 := det_sq h
lemma orientation_one (A : Matrix ι ι ℝ) (h : orientation A = 1) : Special Aᵀ := by
  unfold Special
  rw [Matrix.det_transpose]; exact h
end

theorem S9_det : orientation S9 = -1 := by
  rw [S9,orientation_diag]
  simp [sgnAxis]

theorem S9_action (x : Four) : changeAxes S9 x = mirror x := by
  apply op_injective
  rw [change_op,S9,lift_diag,Matrix.diagonal_transpose]
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [op,Matrix.of_apply,Q,e,pick]
  split_ifs with h
  · have u : ({b,c,d} : Finset Axis).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (cardPair _ _) _)
    have ha : a ∉ ({b,c,d} : Finset Axis) := by
      intro ha; rw [Finset.insert_eq_of_mem ha] at h; omega
    have hh := h
    rw [Finset.card_insert_of_notMem ha] at hh
    have hb : b ∉ ({c,d} : Finset Axis) := by
      intro hb; rw [Finset.insert_eq_of_mem hb] at hh; have := cardPair c d; omega
    rw [Finset.card_insert_of_notMem hb] at hh
    have hc : c ≠ d := by rintro rfl; simp at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha hb
    simp only [mirror,sgnAxis,Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> first | ring1 | grind
  · ring

theorem change_mul (g h : Rotation) (x : Four) :
    changeAxes h (changeAxes g x) = changeAxes (g*h) x := by
  apply op_injective
  simp only [change_op,lift_mul,Matrix.transpose_mul,mul_assoc]

theorem via_special {F : Four → ℝ} (h : Invariant F) (g : Rotation) (hg : g*gᵀ = 1)
    (hd : orientation g = 1) (x : Four) : F (changeAxes g x) = F x := by
  refine h gᵀ _ _ ⟨?_,?_,?_⟩
  · rwa [Matrix.transpose_transpose]
  · exact orientation_one g hd
  · rw [change_op,lift_trans,Matrix.transpose_transpose]

theorem ortho_mul (g h : Rotation) (hg : g*gᵀ = 1) (hh : h*hᵀ = 1) :
    g*h*(g*h)ᵀ = 1 := by
  rw [Matrix.transpose_mul,← mul_assoc,mul_assoc g h hᵀ,hh,mul_one,hg]

theorem S9_cancel (g : Rotation) (x : Four) :
    changeAxes (S9*g) (mirror x) = changeAxes g x := by
  rw [← S9_action,change_mul,← mul_assoc,show S9*S9 = 1 by
    simpa [S9] using S9_sq,one_mul]

theorem average_invariant {f : Four → ℝ} (hf : Invariant f) : OInvariant (average f) := by
  intro g hg x
  unfold average
  rw [← S9_action (changeAxes _ _),change_mul]
  have hgs := ortho_mul g S9 hg S9_sq
  have hsg := ortho_mul S9 g S9_sq hg
  have hh := orientation_sq _ hg
  rcases sq_eq_one_iff.mp hh with hp|hn
  · rw [via_special hf g hg hp,← S9_cancel (g*S9) x,via_special hf _ (ortho_mul _ _ S9_sq hgs)]
    rw [orientation_mul,orientation_mul,hp,S9_det]; norm_num
  · rw [via_special hf _ hgs (by rw [orientation_mul,S9_det,hn]; norm_num),
      ← S9_cancel g x, via_special hf _ hsg (by rw [orientation_mul,S9_det,hn]; norm_num),add_comm]

theorem mirror_degree {n : ℕ} {f : Four → ℝ} (hf : DegreeLE n f) : DegreeLE n (f ∘ mirror) := by
  obtain ⟨p,hp,he⟩ := hf
  let scale (s : Blade) : ℝ := if (9 : Axis) ∈ s.val then -1 else 1
  let coeff (d : Blade →₀ ℕ) := MvPolynomial.coeff d p * ∏ i ∈ d.support, scale i ^ d i
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d (coeff d),
    MvPolynomial.totalDegree_finsetSum_le (fun d hd =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ((MvPolynomial.le_totalDegree hd).trans hp)),?_⟩
  intro x
  rw [Function.comp_apply,← he,MvPolynomial.eval_eq (mirror x) p,map_sum]
  have h (i : Blade) : mirror x i = scale i * x i := by
    unfold mirror scale; split <;> simp
  simp only [MvPolynomial.eval_monomial,h,mul_pow,Finset.prod_mul_distrib,coeff,Finsupp.prod,
    mul_assoc]

theorem average_degree {n : ℕ} {f : Four → ℝ} (hf : DegreeLE n f) :
    DegreeLE n (average f) := (hf.add (mirror_degree hf)).div 2

end MAAT
