import MAATSO10.TraceBound
noncomputable section
namespace MAAT

def AngularOnly (Z : Four) := ∀ a b c d, inside a → inside b → inside c → e Z a b c d = 0

def wtPair (i j : Axis) : ℝ := if core (i,j) then 1 else 0
def weighted (Z : Four) (F : A4) :=
  S (fun a b c d => F a b c d * e Z a b c d ^ 2)

lemma weighted12 (Z : Four) (F : A4) :
    weighted Z (fun a b c d => F b a c d) = weighted Z F := by
  unfold weighted
  conv_rhs => rw [← sum_swap1]
  unfold S
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only; rw [flip₁ Z a b c d,neg_sq]

lemma weighted23 (Z : Four) (F : A4) :
    weighted Z (fun a b c d => F a c b d) = weighted Z F := by
  unfold weighted
  conv_rhs => rw [← sum_swap2]
  unfold S
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only; rw [flip₂ Z a b c d,neg_sq]

lemma weighted34 (Z : Four) (F : A4) :
    weighted Z (fun a b c d => F a b d c) = weighted Z F := by
  unfold weighted
  conv_rhs => rw [← sum_swap3]
  unfold S
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only; rw [flip₃ Z a b c d,neg_sq]

lemma weighted_add (Z : Four) (F G : A4) :
    weighted Z (fun a b c d => F a b c d + G a b c d) = weighted Z F + weighted Z G := by
  simp only [weighted,S,add_mul,Finset.sum_add_distrib]

lemma weighted_pair (Z : Four) : weighted Z (fun a b _ _ => wtPair a b) = weight2 Z := by
  simp only [weighted,S,wtPair,weight2,sqNorm,Fintype.sum_prod_type,restrictRows,
    op,Matrix.of_apply,Q]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split <;> simp

def countPairs (a b c d : Axis) :=
  wtPair a b+wtPair a c+wtPair a d+wtPair b c+wtPair b d+wtPair c d

lemma weighted_count (Z : Four) : weighted Z countPairs = 6 * weight2 Z := by
  have ab := weighted_pair Z
  have ac := (weighted23 Z (fun a b _ _ => wtPair a b)).trans ab
  have ad := (weighted34 Z (fun a _ c _ => wtPair a c)).trans ac
  have bc := (weighted12 Z (fun a _ c _ => wtPair a c)).trans ac
  have bd := (weighted12 Z (fun a _ _ d => wtPair a d)).trans ad
  have cd := (weighted23 Z (fun _ b _ d => wtPair b d)).trans bd
  unfold countPairs
  rw [weighted_add,weighted_add,weighted_add,weighted_add,weighted_add,ab,ac,ad,bc,bd,cd]
  ring

lemma pair_max {Z : Four} (h : AngularOnly Z) (a b c d : Axis) :
    countPairs a b c d * e Z a b c d ^ 2 ≤ e Z a b c d ^ 2 := by
  by_cases hz : e Z a b c d = 0
  · simp [hz]
  have nabc (ha : inside a) (hb : inside b) (hc : inside c) : False := hz (h _ _ _ d ha hb hc)
  have nabd (ha : inside a) (hb : inside b) (hd : inside d) : False := by
    have hh := h _ _ _ c ha hb hd
    rw [flip₃ Z a b c d] at hh
    exact hz (neg_eq_zero.mp hh)
  have nacd (ha : inside a) (hc : inside c) (hd : inside d) : False := by
    have hh := h _ _ _ b ha hc hd
    rw [flip₃ Z a c b d,flip₂ Z a b c d,neg_neg] at hh
    exact hz hh
  have nbcd (hb : inside b) (hc : inside c) (hd : inside d) : False := by
    have hh := h _ _ _ a hb hc hd
    rw [rotate Z b c d a] at hh
    exact hz (neg_eq_zero.mp hh)
  have le : countPairs a b c d ≤ 1 := by
    by_cases ha : inside a <;> by_cases hb : inside b <;>
      by_cases hc : inside c <;> by_cases hd : inside d <;>
      norm_num [countPairs,wtPair,core,ha,hb,hc,hd] <;> tauto
  exact mul_le_of_le_one_left (sq_nonneg _) le

theorem weight_bound {Z : Four} (h : AngularOnly Z) : weight2 Z ≤ 4*N Z := by
  have he : weighted Z countPairs ≤ S (fun a b c d => e Z a b c d ^ 2) := by
    unfold weighted S
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => pair_max h a b c d
  rw [weighted_count,norm_ordered] at he
  linarith
end MAAT
