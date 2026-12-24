import Holes.Transfer
/-! Normal ordering for the two copies. The first recursion moves a
    creation operator through the word in the second copy. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem put_skew (i j : ι) (x : H ι) : put i (put j x) = -put j (put i x) := by
  apply ext_inner_right ℂ
  intro y
  rw [inner_neg_left,adj,adj,adj,adj,take_take j i,inner_neg_right]

def term (x : H ι) : ℕ → H ι → H ι → H ι → ℂ
  | 0, a,b,c => ⟪a,x⟫_ℂ * ⟪b,c⟫_ℂ
  | q+1, a,b,c => ∑ j, term x q (put j a) (take j b) c

theorem term_neg (x : H ι) (q : ℕ) (a b c : H ι) :
    term x q (-a) b c = -term x q a b c := by
  induction q generalizing a b with
  | zero => rw [term,term,inner_neg_left,neg_mul]
  | succ q ih => simp only [term,map_neg,ih,Finset.sum_neg_distrib]

theorem term_sub (x : H ι) (q : ℕ) (a b v c : H ι) :
    term x q a (b-v) c = term x q a b c - term x q a v c := by
  induction q generalizing a b v with
  | zero => rw [term,term,term,inner_sub_left,mul_sub]
  | succ q ih => simp only [term,map_sub,ih,Finset.sum_sub_distrib]

theorem term_zero (x : H ι) (q : ℕ) (a c : H ι) :
    term x q a 0 c = 0 := by
  simpa using term_sub x q a 0 0 c

theorem term_move (x : H ι) (q : ℕ) (i : ι) (a b c : H ι) :
    term x (q+1) a (put i b) c =
      ((q:ℂ)+1)*term x q (put i a) b c +
      (-1:ℂ)^(q+1)*term x (q+1) a b (take i c) := by
  have h (r : ℕ) (u v : H ι) :
      term x (r+1) u (put i v) c =
      term x r (put i u) v c -
        ∑ j, term x r (put j u) (put i (take j v)) c := by
    have e (j : ι) : term x r (put j u) (if j=i then v else 0) c =
        if j=i then term x r (put j u) v c else 0 := by
      split <;> simp only [term_zero]
    rw [term]
    simp only [car',term_sub,e,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
  induction q generalizing a b with
  | zero =>
    rw [h]
    simp only [term,adj i, Nat.cast_zero,zero_add,one_mul,pow_one,neg_mul,sub_eq_add_neg]
  | succ q ih =>
    rw [h]
    have skew (j : ι) : put i (put j a) = -put j (put i a) := put_skew _ _ _
    simp only [ih,skew,term_neg,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_neg_distrib]
    conv_lhs => lhs;rw [term]
    conv_rhs =>
      lhs;rhs;rw [term]
    conv_rhs =>
      rhs;rhs;rw [term]
    rw [Nat.cast_succ,pow_succ (-1:ℂ) (q+1)]
    ring

theorem term_count {n : ℕ} (x : H ι) (q : ℕ) (a b c : H ι) (ha : grade n a) :
    ∑ i, term x q (put i (take i a)) b c = (n:ℂ)*term x q a b c := by
  have e (r : ℕ) (u : ι → H ι) (v : H ι) :
      ∑ i, term x r (u i) v c = term x r (∑ i, u i) v c := by
    induction r generalizing u v with
    | zero => simp only [term,sum_inner,Finset.sum_mul]
    | succ r ih =>
      simp only [term,map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => ih _ _
  rw [e q (fun i => put i (take i a)),count a ha]
  clear ha
  induction q generalizing a b with
  | zero => simp only [term,inner_smul_left,map_natCast,mul_assoc]
  | succ q ih => simp only [term,map_smul,ih,Finset.mul_sum]

def transfer (x : H ι) (q : ℕ) : ℕ → H ι → H ι → H ι → ℂ
  | 0, a,b,c => term x q a b c
  | p+1, a,b,c => ∑ i, transfer x q p (take i a) (put i b) c

theorem transfer_neg (x : H ι) (q p : ℕ) (a b c : H ι) :
    transfer x q p (-a) b c = -transfer x q p a b c := by
  induction p generalizing a b with
  | zero => rw [transfer,transfer,term_neg]
  | succ q ih => simp only [transfer,map_neg,ih, Finset.sum_neg_distrib]

theorem normal_order {n : ℕ} (x : H ι) (q p : ℕ) (a b c : H ι) (ha : grade (n+p) a) :
    transfer x (q+1) (p+1) a b c =
      ((q:ℂ)+1)*n*transfer x q p a b c +
      (-1:ℂ)^(q+p+1)*(∑ i, transfer x (q+1) p (take i a) b (take i c)) := by
  induction p generalizing a b with
  | zero =>
    rw [transfer]
    simp only [transfer,term_move,Finset.sum_add_distrib,←Finset.mul_sum,
      term_count x q a b c ha]
    rw [Nat.add_zero, Nat.add_zero, mul_assoc]
  | succ p ih =>
    rw [transfer]
    have f (i : ι) := ih (take i a) (put i b) (take_grade _ ha i)
    simp only [f,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i j => transfer x (q+1) p (take j (take i a)) (put i b) (take j c))]
    conv_rhs => lhs; rhs; rw [transfer]
    have w (j : ι) : (∑ i, transfer x (q+1) p (take j (take i a)) (put i b) (take j c)) =
        -transfer x (q+1) (p+1) (take j a) b (take j c) := by
      rw [transfer,←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [take_take j i,transfer_neg]
    simp only [w,Finset.sum_neg_distrib]
    rw [show q+p.succ+1=q+p+1+1 by omega,pow_succ (-1:ℂ) (q+p+1)]
    ring

#print axioms normal_order
end ParticleHole
