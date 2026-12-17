import MAATSO10.Coordinates
namespace MAAT

def addFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + addFin n (fun i => f i.succ)
theorem addFin_eq (n : ℕ) (f : Fin n → ℤ) : addFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [addFin]
  | succ n ih => rw [addFin, ih, Fin.sum_univ_succ]

def total (f : PairIx → ℤ) : ℤ := addFin 10 fun a => addFin 10 fun b => f (a,b)
theorem total_eq (f : PairIx → ℤ) : total f = ∑ i, f i := by
  simp only [total,addFin_eq,Fintype.sum_prod_type]

def testFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && testFin n (fun i => f i.succ)

theorem testFin_ok (n : ℕ) (f : Fin n → Bool) (h : testFin n f = true) :
    ∀ i, f i = true := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [testFin,Bool.and_eq_true] at h
    exact Fin.cases h.1 (ih _ h.2)

def test (f : PairIx → PairIx → Bool) : Bool :=
  testFin 10 fun a => testFin 10 fun b => testFin 10 fun c =>
    testFin 10 fun d => f (a,b) (c,d)
theorem test_ok {f : PairIx → PairIx → Bool} (h : test f = true) (i j : PairIx) :
    f i j = true :=
  testFin_ok _ _ (testFin_ok _ _ (testFin_ok _ _ (testFin_ok _ _ h i.1) i.2) j.1) j.2

abbrev Row := List (PairIx × ℤ)
def readRow (r : Row) (j : PairIx) : ℤ :=
  (r.map (fun p => if p.1 == j then p.2 else 0)).sum
def dotRow (r : Row) (g : PairIx → ℤ) : ℤ := (r.map (fun p => p.2 * g p.1)).sum
theorem dotRow_ok (r : Row) (g : PairIx → ℤ) :
    dotRow r g = ∑ j, readRow r j * g j := by
  induction r with
  | nil => simp [readRow,dotRow]
  | cons p r ih =>
    simp only [readRow,dotRow,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] at *
    rw [ih]
    simp

def validTable (f : ℕ → ℤ) (rows : PairIx → Row) :=
  test (fun i j => qZ f i j == readRow (rows i) j)
theorem table_ok {f : ℕ → ℤ} {rows : PairIx → Row} (h : validTable f rows = true)
    (i j : PairIx) : qZ f i j = readRow (rows i) j := by
  exact eq_of_beq (test_ok h i j)

theorem gram_ok {f : ℕ → ℤ} {rows : PairIx → Row} (h : validTable f rows = true)
    (i j : PairIx) : squareZ f i j = dotRow (rows i) (qZ f j) := by
  rw [dotRow_ok]
  exact Finset.sum_congr rfl fun k _ => by rw [table_ok h i]

theorem total_n (f : ℕ → ℤ) :
    nZ f = total (fun i => total fun j => (qZ f i j)^2) := by simp only [total_eq,nZ]
theorem total_c {f : ℕ → ℤ} {rows : PairIx → Row} (h : validTable f rows = true) :
    cZ f = total (fun i => total fun j => dotRow (rows i) (qZ f j) * qZ f i j) := by
  simp only [total_eq,cZ,gram_ok h]
theorem total_t {f : ℕ → ℤ} {rows : PairIx → Row} (h : validTable f rows = true) :
    tZ f = total (fun i => total fun j => (dotRow (rows i) (qZ f j))^2) := by
  simp only [total_eq,tZ,gram_ok h]
end MAAT
