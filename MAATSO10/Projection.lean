import MAATSO10.Probes
import MAATSO10.Realization
noncomputable section
namespace MAAT

def G4 (X : Four) : A4 := fun a b c d => gram (Q X) (a,b) (c,d)
def antisym (G : A4) : A4 := fun a b c d => G a b c d - G a c b d + G a d b c
def ip4 (F H : A4) := S (fun a b c d => F a b c d * H a b c d)

theorem Gflip (X : Four) (a b c d : Axis) :
    G4 X b a c d = -G4 X a b c d := by
  simp only [G4,gram,Q,flip₁ X a b,neg_mul,Finset.sum_neg_distrib]

theorem Gpair (X : Four) (a b c d : Axis) : G4 X c d a b = G4 X a b c d := by
  simp only [G4,gram,mul_comm]

theorem Glast (X : Four) (a b c d : Axis) :
    G4 X a b d c = -G4 X a b c d := by
  rw [Gpair X d c a b,Gflip X c d a b,Gpair X a b c d]

theorem Galt (X : Four) : alt (antisym (G4 X)) := by
  refine ⟨?_,?_,?_⟩ <;> intro a b c d <;> unfold antisym
  · rw [Gflip X a b c d,Gpair X a d b c,Gpair X a c b d]; ring
  · rw [Glast X a d b c]; ring
  · rw [Glast X a b c d]; ring

theorem ip4_anti {F : A4} (G : A4) (h : ∀ a b c d, F a b d c = -F a b c d) :
    ip4 F (antisym G) = ip4 F G - 2*ip4 F (fun a b c d => G a c b d) := by
  have he : S (fun a b c d => F a b c d * G a d b c) =
      -S (fun a b c d => F a b c d * G a c b d) := by
    rw [← sum_swap3 (fun a b c d => F a b c d * G a d b c)]
    simp only [S,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h a b c d,neg_mul]
  unfold S at he
  simp only [ip4,antisym,S,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [he]

theorem ip4_alt {F : A4} (hf : alt F) (G : A4) :
    ip4 F (antisym G) = 3*ip4 F G := by
  rw [ip4_anti _ hf.2.2]
  have he : ip4 F (fun a b c d => G a c b d) = -ip4 F G := by
    unfold ip4
    rw [← sum_swap2 (fun a b c d => F a b c d * G a c b d)]
    simp only [S,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hf.2.1 a b c d,neg_mul]
  rw [he]; ring

theorem ip4_comm (F H : A4) : ip4 F H = ip4 H F := by simp only [ip4,mul_comm]

theorem coord_ip (x y : Four) : ip4 (e x) (e y) = 24 * ∑ i, x i * y i := by
  simpa only [ip4,S,Q,Fintype.sum_prod_type] using coord_dot x y

theorem gradient_component (x : Four) (i : Blade) :
    fderiv ℝ C x (Pi.single i 1) / 6 = pack (antisym (G4 x)) i / 2 := by
  let y : Four := Pi.single i 1
  have hh := coord_ip y (pack (antisym (G4 x)))
  have he : e (pack (antisym (G4 x))) = antisym (G4 x) :=
    funext fun a => funext fun b => funext fun c => funext fun d => e_pack _ (Galt x) a b c d
  rw [he,ip4_alt (e_alt y)] at hh
  have ht : (op x * op x * op y).trace = ip4 (e y) (G4 x) := by
    rw [ip4_comm]
    have hm : (op x * op x * op y).trace = ∑ i, ∑ j, gram (Q x) i j * Q y i j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change (op x * op x * op y) a a = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [op_sq,op_sym y b a]; rfl
    simp only [hm,ip4,S,G4,Fintype.sum_prod_type,Q]
  have hy : ∀ F : Four, (∑ j, y j * F j) = F i := by
    intro F
    simp [y,Pi.single_apply]
  rw [hy] at hh
  rw [cubic_derivative,ht]; linarith only [hh]

theorem Z4_gradient (x : Four) : Z4 x = gradientSq x := by
  let G := G4 x
  let H := antisym G
  let y := pack H
  have hy : e y = H :=
    funext fun a => funext fun b => funext fun c => funext fun d => e_pack _ (Galt x) a b c d
  have hh := coord_ip y y
  rw [hy,show ip4 H H = 3 * ip4 H G from ip4_alt (Galt x) G,
    ip4_comm H G,show ip4 G H = _ from ip4_anti G (Glast x)] at hh
  have hg : ip4 G G = sqNorm (gram (Q x)) := by
    simp only [G,G4,ip4,S,sqNorm,pow_two,Fintype.sum_prod_type]
  have hm : ip4 G (fun a b c d => G a c b d) = twist (gram (Q x)) := by
    simp only [G,G4,ip4,S,twist,Fintype.sum_prod_type]
  rw [hg,hm] at hh
  simp only [gradientSq,gradient_component,div_pow, ← Finset.sum_div]
  change Z4 x = (∑ i, y i ^ 2) / _
  simp only [Z4,pow_two]
  linarith only [hh]
end MAAT
