import MAATSO10.Four

/-! A coordinate proof of D ≥ 0 without choosing an eigenbasis. -/
noncomputable section
namespace MAAT

abbrev Vec := Axis → ℝ
abbrev A3 := Axis → Axis → Axis → ℝ
abbrev A4 := Axis → A3
def alt (R : A4) : Prop :=
  (∀ a b c d, R b a c d = - R a b c d) ∧
  (∀ a b c d, R a c b d = - R a b c d) ∧
  (∀ a b c d, R a b d c = - R a b c d)

theorem e_alt (X : Four) : alt (e X) := ⟨flip₁ X, flip₂ X, flip₃ X⟩

def S (R : A4) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, R a b c d
def contraction (R : A4) (u : Vec) : A3 := fun b c d => ∑ a, u a * R a b c d
def insertVec (u : Vec) (A : A3) : A4 :=
  fun a b c d => u a*A b c d-u b*A a c d+u c*A a b d-u d*A a b c
def lenSq {ι : Type} [Fintype ι] (u : ι → ℝ) := ∑ i, u i ^ 2
def sqA (A : A3) := ∑ b, ∑ c, ∑ d, A b c d ^ 2

lemma sum_swap1 (R : A4) : S (fun a b c d => R b a c d) = S R := by
  unfold S; rw [Finset.sum_comm]
lemma sum_swap2 (R : A4) : S (fun a b c d => R a c b d) = S R := by
  unfold S; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma sum_swap3 (R : A4) : S (fun a b c d => R a b d c) = S R := by
  unfold S
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma contraction_alt {R : A4} (h : alt R) (u : Vec) :
    (∀ a b c, contraction R u b a c = - contraction R u a b c) ∧
    (∀ a b c, contraction R u a c b = - contraction R u a b c) := by
  constructor
  · intro a b c
    simp only [contraction, h.2.1 _ a b c, mul_neg, Finset.sum_neg_distrib]
  · intro a b c
    simp only [contraction, h.2.2 _ _ b c, mul_neg, Finset.sum_neg_distrib]

lemma projection_alt {R : A4} (h : alt R) (u : Vec) :
    alt (insertVec u (contraction R u)) := by
  obtain ⟨p,q⟩ := contraction_alt h u
  refine ⟨?_,?_,?_⟩ <;> intro a b c d <;> unfold insertVec
  · rw [p a b d,p a b c]; ring
  · rw [p b c d,q a b c]; ring
  · rw [q b c d,q a c d]; ring

lemma contraction_twice {R : A4} (h : alt R) (u : Vec) (c d : Axis) :
    (∑ b, u b * contraction R u b c d) = 0 := by
  simp only [contraction, Finset.mul_sum]
  have hz : (∑ b, ∑ a, u b * (u a * R a b c d)) =
      -(∑ b, ∑ a, u b * (u a * R a b c d)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.1 j i c d]; ring
  linarith

lemma contraction_projection {R : A4} (h : alt R) (u : Vec) (b c d : Axis) :
    contraction (insertVec u (contraction R u)) u b c d =
      lenSq u * contraction R u b c d := by
  change (∑ a, u a * (u a * _ - u b * _ + u c * _ - u d * _)) = _
  let A := contraction R u
  calc
    _ = ∑ a, ((u a)^2 * A b c d - u b * (u a*A a c d) +
          u c * (u a*A a b d) - u d * (u a*A a b c)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [A,insertVec]; ring
    _ = _ := by
      simp only [A, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, contraction_twice h, lenSq, mul_zero, sub_zero, add_zero]

lemma adjoint {R : A4} (h : alt R) (u : Vec) (A : A3) :
    S (fun a b c d => R a b c d * insertVec u A a b c d) =
      4 * (∑ b, ∑ c, ∑ d, contraction R u b c d * A b c d) := by
  let L : A4 := fun a b c d => R a b c d * (u a * A b c d)
  let M : A4 := fun a b c d => R a b c d * (u b * A a c d)
  let J : A4 := fun a b c d => R a b c d * (u c * A a b d)
  let H : A4 := fun a b c d => R a b c d * (u d * A a b c)
  have m : S M = -(S L) := by
    rw [← sum_swap1 M]
    simp only [S,M,L,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h.1 a b c d, neg_mul]
  have j : S J = -(S M) := by
    rw [← sum_swap2 J]
    simp only [S,J,M,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h.2.1 a b c d, neg_mul]
  have k : S H = -(S J) := by
    rw [← sum_swap3 H]
    simp only [S,H,J,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h.2.2 a b c d, neg_mul]
  have l : S L = ∑ b, ∑ c, ∑ d, contraction R u b c d * A b c d := by
    simp only [S,L,contraction,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  calc
    _ = S L - S M + S J - S H := by
      simp only [S,L,M,J,H,insertVec,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = _ := by rw [k,j,m,l]; ring

lemma cs_step {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (4*z)^2 ≤ y * (4 * (x * z))) : 4*z ≤ x*y := by
  rcases hz.eq_or_lt with e|e
  · rw [← e,mul_zero]; exact mul_nonneg hx hy
  · apply le_of_mul_le_mul_right _ e
    nlinarith only [h]

theorem contraction_bound {R : A4} (h : alt R) (u : Vec) :
    4 * sqA (contraction R u) ≤ lenSq u * S (fun a b c d => R a b c d ^2) := by
  let A := contraction R u
  let Y := insertVec u A
  let flat (W : A4) (t : Axis × Tri) := W t.1 t.2.1 t.2.2.1 t.2.2.2
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (flat R) (flat Y)
  simp only [flat,Fintype.sum_prod_type] at cs
  have q : S (fun a b c d => R a b c d * Y a b c d) = 4*sqA A := by
    simpa only [sqA, A, pow_two] using (adjoint h u A)
  have p : S (fun a b c d => Y a b c d ^2) = 4 * (lenSq u * sqA A) := by
    simp only [pow_two]
    rw [show S (fun a b c d => Y a b c d * Y a b c d) =
      4 * (∑ b, ∑ c, ∑ d, contraction Y u b c d * A b c d) from
        adjoint (projection_alt h u) u A]
    simp only [Y,A,contraction_projection h,sqA,pow_two,Finset.mul_sum,mul_assoc]
  unfold S at p q
  rw [p, q] at cs
  apply cs_step _ _ _ cs
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _

end MAAT
