import FreeL.Base
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 4500000

def degSum (x : PairAmp) : PairAmp := ![
  degree x 0 + degree x 1, degree x 0 + degree x 2, degree x 0 + degree x 3,
  degree x 0 + degree x 4, degree x 1 + degree x 2, degree x 1 + degree x 3,
  degree x 1 + degree x 4, degree x 2 + degree x 3, degree x 2 + degree x 4,
  degree x 3 + degree x 4]
def gradN (x : PairAmp) := fun i => 2*x i
def gradS (x : PairAmp) := fun i => 8*degSum x i*x i
lemma degrees_total (x : PairAmp) : ∑ i, degree x i = 2*N x := by
  simp [N,degree,Fin.sum_univ_succ]; ring
lemma avg_deg (x : PairAmp) : ∑ i, x i ^ 2 * degSum x i = D x := by
  simp [degSum,D,degree,Fin.sum_univ_succ]; ring

/- Every endpoint value has a complementary partner. Weighting by a test
function of the normalised degree also handles disconnected supports. -/
def q (x : PairAmp) (i : V) := 27/28 * degree x i
lemma paircancel (x : PairAmp) (h : ∀ i, x i = 0 ∨ degSum x i = 28/27)
    (f : ℝ → ℝ) (odd : ∀ a b, a+b=1 → f a + f b = 0) :
    ∑ i, q x i * f (q x i) = 0 := by
  let u := fun i => f (q x i)
  have he (i : Fin 10) (a b : V) (eq : degSum x i = degree x a + degree x b) :
      x i ^ 2 * (u a + u b) = 0 := by
    rcases h i with z|s
    · simp [z]
    · have ab : q x a + q x b = 1 := by unfold q; linarith
      rw [show u a + u b = 0 from odd _ _ ab,mul_zero]
  have e0 := he 0 0 1 rfl
  have e1 := he 1 0 2 rfl
  have e2 := he 2 0 3 rfl
  have e3 := he 3 0 4 rfl
  have e4 := he 4 1 2 rfl
  have e5 := he 5 1 3 rfl
  have e6 := he 6 1 4 rfl
  have e7 := he 7 2 3 rfl
  have e8 := he 8 2 4 rfl
  have e9 := he 9 3 4 rfl
  change ∑ i, 27/28 * degree x i * u i = 0
  simp only [Fin.sum_univ_succ]
  simp [degree]
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]

lemma denominator (m n : ℕ) (hm : 0 < m) (hs : m+n ≤ 5) (t : ℝ)
    (ht : m*t = n*(1-t)) : ∃ k : ℤ, 60*t = k := by
  have q : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → j ∣ 60 := by
    intro j h l; interval_cases j <;> decide
  obtain ⟨z,hz⟩ := q (m+n) (by omega) hs
  refine ⟨(n*z : ℕ),?_⟩
  have r : (60:ℝ) = (m+n:ℝ)*z := by exact_mod_cast hz
  push_cast
  rw [r]
  linear_combination (z:ℝ)*ht

theorem sixtieths (x : PairAmp) (h : ∀ i, x i = 0 ∨ degSum x i = 28/27)
    (i : V) : ∃ k : ℤ, 60*q x i = k := by
  classical
  let t := q x i
  by_cases mid : t=1-t
  · exact ⟨30,by change 60*t = _; norm_num; linarith⟩
  let U := fun z => Finset.univ.filter (fun j => q x j = z)
  have pos : 0 < (U t).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have dis : Disjoint (U t) (U (1-t)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact mid ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)
  have sz : (U t).card + (U (1-t)).card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint dis]
    simpa [V] using Finset.card_le_univ (U t ∪ U (1-t))
  let fun1 := fun a z : ℝ => if z = a then (1:ℝ) else 0
  have sum (a : ℝ) : ∑ j, q x j * fun1 a (q x j) = (U a).card * a := by
    calc
      _ = ∑ j ∈ U a, q x j := by simp [U,Finset.sum_filter,fun1]
      _ = ∑ _j ∈ U a, a := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = _ := by simp
  have z := paircancel x h (fun a => fun1 t a - fun1 (1-t) a) (by
    intro a b eq
    have e : b = t ↔ a = 1-t := by constructor <;> intro <;> linarith
    have d : b = 1-t ↔ a = t := by constructor <;> intro <;> linarith
    simp only [fun1,e,d]; ring)
  simp only [mul_sub,Finset.sum_sub_distrib,sum] at z
  exact denominator _ _ pos sz t (by linarith)

theorem no_flat (x : PairAmp) (h : Feasible x) :
    ¬ (∀ i, x i = 0 ∨ degSum x i = 28/27) := by
  intro f
  choose z hz using sixtieths x f
  have t : (∑ i, (z i : ℝ)) = 60 * (27/28 * (2*1)) := by
    simp_rw [← hz,q]
    rw [← Finset.mul_sum, ← Finset.mul_sum, degrees_total, h.1]
  have u : (7:ℝ)*↑(∑ i, z i) = 810 := by push_cast; linarith
  have v : (7:ℤ)*(∑ i,z i) = 810 := by exact_mod_cast u
  omega

theorem regular (x : PairAmp) (h : Feasible x) (a b : ℝ)
    (r : ∀ i, a*gradN x i+b*gradS x i=0) : a = 0 ∧ b = 0 := by
  have m : (2*a)*N x+(8*b)*D x = 0 := by
    unfold N
    rw [← avg_deg,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have t := r i
    unfold gradN gradS at t
    linear_combination x i * t
  rw [h.1,show D x = 28/27 by linarith [h.2]] at m
  by_cases hb : b=0
  · exact ⟨by linarith,hb⟩
  exfalso
  apply no_flat x h
  intro i
  by_cases hi : x i=0
  · exact Or.inl hi
  right
  have t := r i
  unfold gradN gradS at t
  have u : (2*a+8*b*degSum x i)*x i=0 := by linarith
  have v := (mul_eq_zero.mp u).resolve_right hi
  have g : b*(degSum x i-28/27)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hb)
end PairBox.Free
