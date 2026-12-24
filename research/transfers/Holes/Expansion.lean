import Holes.Order
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem term_commute (x : H ι) (q : ℕ) (i : ι) (a b c : H ι) :
    term x q (put i a) b c = (-1:ℂ)^q * term (take i x) q a b c := by
  induction q generalizing a b with
  | zero => rw [term,term,adj,pow_zero,one_mul]
  | succ q ih =>
    rw [term,term]
    have s (j : ι) : put j (put i a) = -put i (put j a) := put_skew _ _ _
    simp only [s,term_neg,ih,Finset.sum_neg_distrib,← Finset.mul_sum]
    rw [pow_succ]
    ring

def G (x : H ι) (p q : ℕ) : ℕ → H ι → ℂ
  | 0,a => transfer x q p a x a
  | k+1,a => ∑ i, G x p q k (take i a)

theorem reduce {n : ℕ} (x : H ι) (p q k : ℕ) (a : H ι) (ha : grade (n+p+k) a) :
    G x (p+1) (q+1) k a =
      ((q:ℂ)+1)*n*G x p q k a + (-1:ℂ)^(q+p+1)*G x p (q+1) (k+1) a := by
  induction k generalizing a with
  | zero => rw [G,G,G];exact normal_order x q p a x a ha
  | succ k ih =>
    rw [G,G,G,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ih _ (take_grade _ ha i)

theorem expansion (x : H ι) (hx : grade 4 x) :
    transfer x 4 4 x x x = 576*G x 0 0 0 x - 576*G x 0 1 1 x -
      144*G x 0 2 2 x + 16*G x 0 3 3 x + G x 0 4 4 x := by
  change G x 4 4 0 x = _
  rw [reduce (n:=1) x 3 3 0 x hx,
    reduce (n:=2) x 2 2 0 x hx,reduce (n:=1) x 2 3 1 x hx,
    reduce (n:=3) x 1 1 0 x hx,reduce (n:=2) x 1 2 1 x hx,reduce (n:=1) x 1 3 2 x hx,
    reduce (n:=4) x 0 0 0 x hx,reduce (n:=3) x 0 1 1 x hx,
    reduce (n:=2) x 0 2 2 x hx,reduce (n:=1) x 0 3 3 x hx]
  ring

def energy : ℕ → H ι → H ι → ℝ
  | 0,x,a => ‖⟪a,x⟫_ℂ‖^2
  | q+1,x,a => ∑ i, energy q (take i x) a

def gain (x : H ι) (q : ℕ) : ℕ → H ι → ℝ
  | 0,a => energy q x a
  | k+1,a => ∑ i, gain x q k (take i a)

def sign : ℕ → ℂ
  | 0 => 1
  | q+1 => (-1:ℂ)^q * sign q

theorem term_energy (q : ℕ) (x a : H ι) :
    term x q a x a = sign q * energy q x a := by
  induction q generalizing x with
  | zero =>
    rw [term,sign,energy,one_mul,norm_cpl,inner_conj_symm,mul_comm]
  | succ q ih =>
    rw [term,sign,energy]
    simp only [term_commute,ih,← Finset.mul_sum,Complex.ofReal_sum,mul_assoc]

theorem g_gain (x : H ι) (q k : ℕ) (a : H ι) :
    G x 0 q k a = sign q * gain x q k a := by
  induction k generalizing a with
  | zero => rw [G,transfer,gain,term_energy]
  | succ k ih =>
    rw [G,gain]
    simp only [ih,←Finset.mul_sum,Complex.ofReal_sum]

omit [LinearOrder ι] in
theorem norm_canonical (x : H ι) (hu : ‖x‖^2=1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (↑‖x‖:ℂ)^2 = _
  rw [←Complex.ofReal_pow,hu,Complex.ofReal_one]

theorem gain4 (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1) : gain x 4 4 x = 576 := by
  have vac (i j k l : ι) : grade 0 (take l (take k (take j (take i x)))) :=
    take_grade _ (take_grade _ (take_grade _ (take_grade x hx i) j) k) l
  have e (u v : H ι) (a : grade 0 u) (b : grade 0 v) :
      ‖⟪u,v⟫_ℂ‖^2 = ‖u‖^2 * ‖v‖^2 := by
    have d (w : H ι) (c : grade 0 w) : ‖w‖^2 = ‖w ∅‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) ?_
      intro s _ ne
      rw [c s (by simpa using ne)]
      simp
    rw [inner_vac _ _ a,norm_mul,mul_pow, RCLike.norm_conj,d u a,d v b]
  have sum : ∑ i, ∑ j, ∑ k, ∑ l, ‖take l (take k (take j (take i x)))‖^2 = 24 := by
    simp only [trace_take _ (take_grade _ (take_grade _ (take_grade x hx _) _) _),
      ← Finset.mul_sum, trace_take _ (take_grade _ (take_grade x hx _) _),
      trace_take _ (take_grade x hx _),trace_take _ hx,hu]
    norm_num
  simp only [gain,energy,e _ _ (vac _ _ _ _) (vac _ _ _ _),← Finset.mul_sum,
    ←Finset.sum_mul,sum]
  norm_num

theorem gain3 (x : H ι) (hx : grade 4 x) : gain x 3 3 x = 36*S x := by
  let a (p : ι × ι × ι) (i : ι) := take p.2.2 (take p.2.1 (take p.1 (take i x))) ∅
  have h (i j k l : ι) : grade 0 (take l (take k (take j (take i x)))) :=
    take_grade _ (take_grade _ (take_grade _ (take_grade x hx i) j) k) l
  have b (i j k l : ι) : take l (take k (take j (take i x))) ∅ = -a (i,j,k) l := by
    rw [take_take l k,take_take l j,take_take l i]
    simp only [map_neg,neg_neg,PiLp.neg_apply]
    rfl
  have b2 (i j k r s t : ι) :
      ⟪take k (take j (take i x)),take t (take s (take r x))⟫_ℂ =
      ∑ u, conj (a (i,j,k) u) * a (r,s,t) u := by
    have e := inner_trace (take k (take j (take i x))) _
      (take_grade _ (take_grade _ (take_grade x hx r) s) t)
    simp only [Nat.cast_one,one_mul] at e
    rw [← e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_vac _ _ (h i j k u),b,b,map_neg,neg_mul_neg]
  have b1 (i k : ι) :
      ∑ p : ι × ι × ι, conj (a p i) * a p k = 6 * one x i k := by
    simp only [Fintype.sum_prod_type]
    have t (r s u : ι) : conj (a (r,s,u) i) * a (r,s,u) k =
        ⟪take u (take s (take r (take i x))),take u (take s (take r (take k x)))⟫_ℂ :=
      (inner_vac _ _ (h i r s u)).symm
    simp only [t,inner_trace _ _ (take_grade _ (take_grade _ (take_grade x hx k) _) _),
      inner_trace _ _ (take_grade _ (take_grade x hx k) _),←Finset.mul_sum,
      inner_trace _ _ (take_grade x hx k)]
    unfold one
    norm_num
    ring
  have g := gram_flip a
  simp_rw [b1,norm_mul,mul_pow] at g
  simp only [Fintype.sum_prod_type,← b2] at g
  simp only [gain,energy]
  rw [g]
  simp only [← Finset.mul_sum]
  rw [show ‖(6:ℂ)‖ = 6 by norm_num,S]
  ring

theorem ordered_residual (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1) :
    transfer x 4 4 x x x = 576 * (residual 4 x : ℂ) := by
  have g0 : gain x 0 0 x = 1 := by rw [gain,energy,norm_canonical _ hu,norm_one,one_pow]
  have g1 : gain x 1 1 x = S x := by simp only [gain,energy,S,one]
  have g2 : gain x 2 2 x = 4*Q x := by simp only [gain,energy,Q,two];ring
  rw [expansion _ hx]
  simp only [g_gain,g0,g1,g2,gain3 x hx,gain4 x hx hu,sign]
  unfold residual count2 delta
  push_cast
  ring

#print axioms ordered_residual
end ParticleHole
