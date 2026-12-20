import Proof28.FullSpectrum
noncomputable section
namespace PairBox.Free
open Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

def lo : E → V := ![0,0,0,0,1,1,1,2,2,3]
def hi : E → V := ![1,2,3,4,2,3,4,3,4,4]

def row : Two → ℕ × ℕ
  | .inl i => (2*i.val,2*i.val+1)
  | .inr (e,t) => (2*(lo e).val+t.val/2,2*(hi e).val+t.val%2)

-- The ten nonzero determinant slots, indexed by the bitset of orbitals.
def slot (n : ℕ) : Option E :=
  if n=15 then some 0 else if n=51 then some 1 else if n=195 then some 2 else
  if n=771 then some 3 else if n=60 then some 4 else if n=204 then some 5 else
  if n=780 then some 6 else if n=240 then some 7 else if n=816 then some 8 else
  if n=960 then some 9 else none

def negSign (a b c d : ℕ) : Bool :=
  ((decide (c<a) ^^ decide (d<a)) ^^ (decide (c<b) ^^ decide (d<b)))

def blade (i j : Two) : Option (E × Bool) :=
  let (a,b) := row i
  let (c,d) := row j
  if a=c ∨ a=d ∨ b=c ∨ b=d then none
  else (slot (2^a + 2^b + 2^c + 2^d)).map fun e => (e,negSign a b c d)

def blockTag : Two → Two → Option (E × Bool)
  | .inl i, .inl j => (slot (3*4^i.val + 3*4^j.val)).map fun e => (e,false)
  | .inr i, .inr j =>
    if partner i = j then some (i.1, decide (i.2.val=0 ∨ i.2.val=3)) else none
  | _,_ => none

def readTag (z : CPair) : Option (E × Bool) → ℂ
  | none => 0
  | some (e,b) => if b then -z e else z e

theorem row_sorted : ∀ i, (row i).1 < (row i).2 ∧ (row i).2 < 10 := by decide
theorem row_complete : ∀ i j : Fin 10, i < j → ∃ k, row k = (i.val,j.val) := by decide
theorem slot_order : ∀ e : E, slot (3*4^(lo e).val+3*4^(hi e).val) = some e := by decide
theorem blade_blocks : ∀ i j : Two, blade i j = blockTag i j := by decide

def fockQ (z : CPair) : Matrix Two Two ℂ := Matrix.of fun i j => readTag z (blade i j)

theorem signed_blocks (z : CPair) : fockQ z = contraction z := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rw [fockQ, Matrix.of_apply, blade_blocks]
  · fin_cases i <;> fin_cases j <;> rfl
  · rfl
  · rfl
  · change readTag z (if partner i = j then some (i.1, decide (i.2.val=0 ∨ i.2.val=3))
      else none) = if partner i = j then signM i.2 * z i.1 else 0
    split
    · rcases i with ⟨e,k⟩
      fin_cases k <;> simp [readTag,signM]
    · rfl

theorem fock_gamma (z : CPair) : (1/6:ℂ) • gram (fockQ z) = gamma2 z := by
  rw [signed_blocks]; rfl

end PairBox.Free
