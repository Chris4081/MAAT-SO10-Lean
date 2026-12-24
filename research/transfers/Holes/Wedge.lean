import Holes.Expansion
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 600000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def block (x : H ι) (i j k l : ι) := take l (take k (take j (take i x)))
def contraction4 (x : H ι) := ∑ i, ∑ j, ∑ k, ∑ l,
  conj (block x i j k l ∅) • block (dual x) i j k l

theorem rev4 (x : H ι) (i j k l : ι) :
    take i (take j (take k (take l x))) = block x i j k l := by
  rw [take_take i j,take_take i k,take_take i l]
  simp only [map_neg,neg_neg]
  rw [take_take j k,take_take j l]
  simp only [map_neg,neg_neg]
  rw [take_take k l,neg_neg]
  rfl

theorem move4 (x : H ι) (u : ι) (i j k l : ι) :
    take u (block x i j k l) = block (take u x) i j k l := by
  unfold block
  rw [take_take u l,take_take u k,take_take u j,take_take u i]
  simp only [map_neg,neg_neg]

theorem term4 (x : H ι) (hx : grade 4 x) (i j k l a b c d : ι) :
    ⟪put d (put c (put b (put a (block x i j k l)))),x⟫_ℂ *
      ⟪block (put l (put k (put j (put i x)))) a b c d,x⟫_ℂ =
    ⟪conj (block x a b c d ∅) • block (dual x) a b c d,
      conj (block x i j k l ∅) • block (dual x) i j k l⟫_ℂ := by
  have v : grade 0 (block x i j k l) :=
    take_grade _ (take_grade _ (take_grade _ (take_grade x hx i) j) k) l
  have A : ⟪block (put l (put k (put j (put i x)))) a b c d,x⟫_ℂ =
      ⟪block (dual x) a b c d, block (dual x) i j k l⟫_ℂ := by
    unfold block
    rw [take_adj d,take_adj c,take_adj b,take_adj a,←dual_inner]
    simp only [←dual_take]
    rw [rev4]
    rfl
  rw [A,adj d,adj c,adj b,adj a,rev4,inner_vac _ _ v,
    inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  ring

theorem transfer4 (x : H ι) (hx : grade 4 x) :
    transfer x 4 4 x x x = ⟪contraction4 x,contraction4 x⟫_ℂ := by
  unfold contraction4
  rw [transfer,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transfer,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transfer,inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transfer,inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [transfer]
  rw [term,sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [term,sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [term,sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [term,sum_inner]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [term]
  exact term4 x hx i j k l a b c d

theorem contracted_residual (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1) :
    ‖contraction4 x‖^2 = 576 * residual 4 x := by
  have e := (transfer4 x hx).symm.trans (ordered_residual x hx hu)
  rw [inner_self_eq_norm_sq_to_K] at e
  change (↑‖contraction4 x‖:ℂ)^2 = _ at e
  exact_mod_cast e

theorem block_trace (x y : H ι) (hx : grade 4 x) (hy : grade 4 y) :
    (∑ i, ∑ j, ∑ k, ∑ l, conj (block x i j k l ∅) * block y i j k l ∅) =
    24 * ⟪x,y⟫_ℂ := by
  have e (i j k l : ι) : conj (block x i j k l ∅) * block y i j k l ∅ =
      ⟪take l (take k (take j (take i x))),take l (take k (take j (take i y)))⟫_ℂ :=
    (inner_vac _ _ (take_grade _ (take_grade _ (take_grade _ (take_grade x hx i) j) k) l)).symm
  simp only [e,inner_trace _ _ (take_grade _ (take_grade _ (take_grade y hy _) _) _),
    inner_trace _ _ (take_grade _ (take_grade y hy _) _),inner_trace _ _ (take_grade y hy _),
    inner_trace _ _ hy,←Finset.mul_sum]
  norm_num
  ring

theorem contraction4_grade {m : ℕ} (x : H ι) (hx : grade 4 x)
    (d : Fintype.card ι = 8+m) : grade m (contraction4 x) := by
  have g : grade (m+4) (dual x) := dual_grade _ hx (by omega)
  have f (i j k l : ι) : grade m (block (dual x) i j k l) :=
    take_grade _ (take_grade _ (take_grade _ (take_grade _ g i) j) k) l
  intro s ne
  simp only [contraction4,eval_sum,PiLp.smul_apply,smul_eq_mul,f _ _ _ _ _ ne,mul_zero,
    Finset.sum_const_zero]

theorem compatible8 (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1)
    (d : Fintype.card ι = 8) : Compatible x := by
  have v := contraction4_grade (m:=0) x hx d
  have e : contraction4 x ∅ = 24 * ⟪x,dual x⟫_ℂ := by
    simp only [contraction4,eval_sum,PiLp.smul_apply,smul_eq_mul]
    exact block_trace _ _ hx (dual_grade _ hx d)
  have t := contracted_residual x hx hu
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)] at t
  · rw [e,norm_mul,mul_pow,show ‖(24:ℂ)‖=24 by norm_num] at t
    rw [Compatible,if_pos d]
    linarith only [t]
  · intro s _ ne
    rw [v s (by simpa using ne)]
    simp

theorem compatible9 (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2=1)
    (d : Fintype.card ι = 9) : Compatible x := by
  have v := contraction4_grade (m:=1) x hx d
  have e (u : ι) : take u (contraction4 x) ∅ = 24 * direction x u := by
    simp only [contraction4,map_sum,map_smul,move4,eval_sum,PiLp.smul_apply,smul_eq_mul]
    exact block_trace _ _ hx (take_grade _ (dual_grade _ hx d) u)
  have eq (u : ι) : ‖take u (contraction4 x)‖^2 = 576 * ‖direction x u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · rw [e,norm_mul,mul_pow,show ‖(24:ℂ)‖=24 by norm_num]
      ring
    · intro s _ ne
      rw [take_grade _ v u s (by simpa using ne)]
      simp
  have t := trace_take _ v
  simp only [eq,← Finset.mul_sum,←EuclideanSpace.norm_sq_eq,contracted_residual _ hx hu,
    Nat.cast_one,one_mul] at t
  rw [Compatible,if_neg (by omega : Fintype.card ι ≠ 8),W]
  linarith only [t]

#print axioms compatible8
#print axioms compatible9
end ParticleHole
