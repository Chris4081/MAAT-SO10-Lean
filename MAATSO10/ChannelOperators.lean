import MAATSO10.ChannelSpectrum
/-! The two commuting operators on ordered alternating arrays.
The tensor norm on four-forms uses 1/24 for a block, hence 1/576 here. -/
noncomputable section
namespace MAAT.Channels
set_option maxHeartbeats 1500000
open Label

/-- Slot formula for L. A pair of infinitesimal rotations summed over
coordinate planes gives trace-and-reinsert minus exchange. -/
def L (T : Eight) : Eight := (1:ℝ) • capAll T + (-1:ℝ) • swapOne T
/-- Compressed two-slot exchange. See R_pair below for the matrix element. -/
def R (T : Eight) : Eight :=
  (1/4:ℝ) • swapOne (swapOne T) + (1:ℝ) • ((3/2:ℝ) • swapOne T + (-4:ℝ) • T)
lemma Shape.left {T : Eight} (ht : Shape T) : Shape (L T) :=
  ht.cap_ok.lin ht.swapOne_ok _ _
lemma Shape.right {T : Eight} (ht : Shape T) : Shape (R T) :=
  ht.swapOne_ok.swapOne_ok.lin (ht.swapOne_ok.lin ht _ _) _ _

lemma ip_lin (F T W : Eight) (r s : ℝ) :
    ip F (r • T + s • W) = r * ip F T + s * ip F W := by
  simp only [ip,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    mul_add,Finset.sum_add_distrib,mul_left_comm]

/-- Exactly 36 times pair exchange, compressed to the symmetric alternating subspace. -/
theorem R_pair {F T : Eight} (hf : Shape F) (ht : Shape T) :
    ip F (R T) = 36*d022 F T := by
  rw [R,ip_lin,ip_lin,← d040_ip,← d040_ip,← d040_ip,d040_swap hf ht.swapOne_ok,
    d031_swap hf ht,d040_swap hf ht]
  ring

def leftValue (i : Label) := traceIn i - exchange i
def rightValue (i : Label) := (exchange i)^2/4 + 3/2*exchange i - 4

lemma left_action (i : Label) {F T : Eight} (hf : Shape F) (ht : Shape T) :
    component i F (L T) = leftValue i * component i F T := by
  rw [L,component_lin,component_cap i hf ht,component_swap i hf ht,leftValue]
  ring
lemma right_action (i : Label) {F T : Eight} (hf : Shape F) (ht : Shape T) :
    component i F (R T) = rightValue i * component i F T := by
  rw [R,component_lin,component_lin,component_swap i hf ht.swapOne_ok,
    component_swap i hf ht,rightValue]
  ring

/-- A spectral factor (A - b I)/(a-b). -/
def factor (A : Eight → Eight) (a b : ℝ) (T : Eight) : Eight :=
  (1/(a-b)) • A T + (-b/(a-b)) • T
def lag (x a b : ℝ) := (x-b)/(a-b)

def selectMinus (T : Eight) := factor R (-6) 6 (factor R (-6) 36 T)
def proj5940 (T : Eight) := factor L 2 6 (factor L 2 12 (selectMinus T))
def proj2100 (T : Eight) := factor L 6 2 (factor L 6 12 (selectMinus T))
def proj45 (T : Eight) := factor R 36 6 (factor R 36 (-6) T)

lemma Shape.lf {T : Eight} (h : Shape T) (a b : ℝ) : Shape (factor L a b T) :=
  h.left.lin h _ _
lemma Shape.rf {T : Eight} (h : Shape T) (a b : ℝ) : Shape (factor R a b T) :=
  h.right.lin h _ _
lemma Shape.sel {T : Eight} (h : Shape T) : Shape (selectMinus T) :=
  (h.rf _ _).rf _ _

lemma left_factor (i : Label) {F T : Eight} (hf : Shape F) (ht : Shape T) (a b : ℝ) :
    component i F (factor L a b T) = lag (leftValue i) a b * component i F T := by
  rw [factor,component_lin,left_action i hf ht,lag]; ring
lemma right_factor (i : Label) {F T : Eight} (hf : Shape F) (ht : Shape T) (a b : ℝ) :
    component i F (factor R a b T) = lag (rightValue i) a b * component i F T := by
  rw [factor,component_lin,right_action i hf ht,lag]; ring

/-- A map that selects a particular joint channel in the full bilinear pairing. -/
structure Selects (A : Eight → Eight) (j : Label) : Prop where
  shape : ∀ {T}, Shape T → Shape (A T)
  filter : ∀ i {F T}, Shape F → Shape T →
    component i F (A T) = if i = j then component i F T else 0

lemma minus_factor (i : Label) {F T : Eight} (hf : Shape F) (ht : Shape T) :
    component i F (selectMinus T) = lag (rightValue i) (-6) 6 *
      (lag (rightValue i) (-6) 36 * component i F T) := by
  rw [selectMinus,right_factor i hf (ht.rf _ _),right_factor i hf ht]

theorem filter5940 : Selects proj5940 .three := by
  refine ⟨fun h => (h.sel.lf _ _).lf _ _,?_⟩
  intro i F T hf ht
  rw [proj5940,left_factor i hf (ht.sel.lf _ _),left_factor i hf ht.sel,minus_factor i hf ht]
  cases i <;> (first | rw [if_pos rfl] | rw [if_neg (by decide)]) <;> norm_num [lag,leftValue,rightValue,exchange,traceIn]
theorem filter2100 : Selects proj2100 .four := by
  refine ⟨fun h => (h.sel.lf _ _).lf _ _,?_⟩
  intro i F T hf ht
  rw [proj2100,left_factor i hf (ht.sel.lf _ _),left_factor i hf ht.sel,minus_factor i hf ht]
  cases i <;> (first | rw [if_pos rfl] | rw [if_neg (by decide)]) <;> norm_num [lag,leftValue,rightValue,exchange,traceIn]
theorem filter45 : Selects proj45 .eight := by
  refine ⟨fun h => (h.rf _ _).rf _ _,?_⟩
  intro i F T hf ht
  rw [proj45,right_factor i hf (ht.rf _ _),right_factor i hf ht]
  cases i <;> (first | rw [if_pos rfl] | rw [if_neg (by decide)]) <;> norm_num [lag,rightValue,exchange]

end MAAT.Channels
