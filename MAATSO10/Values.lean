import MAATSO10.Sparse
noncomputable section
namespace MAAT

def twist (G : Tensor) : ℝ := ∑ i, ∑ j, G i j * G (i.1,j.1) (i.2,j.2)
def Z4 (x : Four) : ℝ :=
  (sqNorm (gram (Q x)) - 2*twist (gram (Q x))) / 32

def partialTr (G : Tensor) (a b : Axis) := ∑ i, G (a,i) (b,i)
theorem T_partial (x : Four) (a b : Axis) :
    T x a b = partialTr (gram (Q x)) a b / 6 := by
  simp only [T,partialTr,Q,gram,slices,Fintype.sum_prod_type]

def gtest (f : ℕ → ℤ) (A B : PairIx → Row) :=
  test (fun i j => dotRow (A i) (qZ f j) == readRow (B i) j)

def invZ (f : ℕ → ℤ) (B : PairIx → Row) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let g i := readRow (B i)
  let t (a b : Axis) := addFin 10 fun k => g (a,k) (b,k)
  (total (fun i => g i i), total (fun i => dotRow (B i) (qZ f i)),
    total (fun i => dotRow (B i) (g i)),
    addFin 10 fun a => addFin 10 fun b => (t a b)^2,
    total (fun i => dotRow (B i) (fun j => g (i.1,j.1) (i.2,j.2))))

def data4 (x : Four) : ℝ × ℝ × ℝ × ℝ × ℝ := (N x,D x,P x,Z4 x,C x)
def decode (w : ℤ × ℤ × ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let n : ℝ := w.1 / 24
  let c : ℝ := w.2.1 / 8
  let u := w.2.2.1
  let t := w.2.2.2.1
  let s := w.2.2.2.2
  (n,4*n^2-t/36,6*n^2-u/16,((u:ℝ)-2*s)/32,c)

theorem data4_cert {f : ℕ → ℤ} {A B : PairIx → Row}
    (h : validTable f A = true) (k : gtest f A B = true) :
    data4 (integerForm f) = decode (invZ f B) := by
  have he : ∀ i j, readRow (B i) j = squareZ f i j := by
    intro i j
    rw [gram_ok h]
    exact (eq_of_beq (test_ok k i j)).symm
  have hm : ∀ i j, (readRow (B i) j : ℝ) = gram (Q (integerForm f)) i j := by
    intro i j; rw [he,gram_cast]
  have hn : N (integerForm f) = (∑ i, (readRow (B i) i : ℝ))/24 := by
    simp only [hm,N,sqNorm,gram,pow_two]
  have ht : sqNorm (T (integerForm f)) =
      (∑ a : Axis, ∑ b : Axis, (∑ i, (readRow (B (a,i)) (b,i) : ℝ))^2)/36 := by
    simp only [hm,sqNorm,T_partial,partialTr,div_pow, ← Finset.sum_div]; norm_num
  unfold data4 D P Z4 tr4 C decode invZ twist
  rw [ht]
  simp only [total_eq,addFin_eq,dotRow_ok,Int.cast_sum,Int.cast_mul,
    hn,hm,entry_cast,gram_cast,sqNorm,pow_two]
end MAAT
