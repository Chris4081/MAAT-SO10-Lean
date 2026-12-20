import BridgeCheck.Phases
noncomputable section
namespace MAAT.Bridge
open Complex
set_option maxHeartbeats 3200000
/-- Each row consists of the three pair blades and, for each missing pair k,
    the four mixed blades 13,24,14,23 on its ordered four-axis complement. -/
structure Fifteen where
  diag : CRow
  x13 : CRow
  x24 : CRow
  x14 : CRow
  x23 : CRow

def mixedMass (v : Fifteen) := ns v.x13+ns v.x24+ns v.x14+ns v.x23
def rawQ (l : Frame3) (v : Fifteen) :=
  (cq l v.diag - cv l v.x13 v.x24 + cv l v.x14 v.x23).re
def flip (u : Row) : Row := ⟨-u.a,-u.b,-u.c⟩
def toSlice (v : Fifteen) : Slice :=
  ⟨realPart v.diag,imagPart v.diag,
   ![realPart v.x13,imagPart v.x13,realPart v.x14,imagPart v.x14],
   ![flip (realPart v.x24),imagPart v.x24,realPart v.x23,reverseIm v.x23]⟩

lemma mixed (v : Fifteen) :
    (∑ j, (sq ((toSlice v).left j) + sq ((toSlice v).right j))) = mixedMass v := by
  simp [toSlice,Fin.sum_univ_succ,flip,mixedMass,sq,realPart,imagPart,reverseIm,ns,normSq_apply]
  ring

theorem row_identities (l : Frame3) (v : Fifteen) :
    size (toSlice v)=ns v.diag+mixedMass v ∧ coupling l (toSlice v)=rawQ l v ∧
    line l (toSlice v)=normSq (pr l v.diag)/3 := by
  refine ⟨?_,?_,?_⟩
  · rw [size,mixed,(signs_complex l v.diag v.diag).1]; rfl
  · rw [coupling,rawQ,Complex.add_re,Complex.sub_re,(signs_complex l v.diag v.diag).2.1,
        (signs_complex l v.x13 v.x24).2.2.2.1,(signs_complex l v.x14 v.x23).2.2.2.1]
    simp [toSlice,Fin.sum_univ_succ,off,flip,reverseIm,imagPart]
    ring
  · rw [line,(signs_complex l v.diag v.diag).2.2.1]; rfl

abbrev Ninety := Fin 6 → Fifteen
def unpack (c : Ninety) : Central := fun i => toSlice (c i)
def rawMass (c : Ninety) := ∑ i, (ns (c i).diag+mixedMass (c i))
def rawCross (l : Frame3) (c : Ninety) := ∑ i, rawQ l (c i)
def rawLine (l : Frame3) (c : Ninety) := ∑ i, normSq (pr l (c i).diag)/3
def diff (r : CRow) (k : ℝ) : CRow := ⟨r.x-k,r.y-k,r.z-k⟩
def rawDist (c : Ninety) :=
  ∑ i, (ns (diff (c i).diag (target (unpack c) i)) + mixedMass (c i))

theorem all_coordinates (l : Frame3) (c : Ninety) :
    mass (unpack c)=rawMass c ∧ totalQ l (unpack c)=rawCross l c ∧
    totalLine l (unpack c)=rawLine l c ∧ centralDist (unpack c)=rawDist c := by
  refine ⟨Finset.sum_congr rfl fun i _ => (row_identities l (c i)).1,
    Finset.sum_congr rfl fun i _ => (row_identities l (c i)).2.1,
    Finset.sum_congr rfl fun i _ => (row_identities l (c i)).2.2,?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [← mixed (c i)]
  apply congrArg (· + _)
  generalize target (unpack c) i = k
  simp [unpack,toSlice,sq,shift,diff,realPart,imagPart,ns,normSq_apply]
  ring

/-- The adapted C block here has all 90 complex inputs, including the orientation
    of the two kinds of complementary mixed blades. The hypotheses on the other
    sectors and their wedge energies are still needed. -/
theorem adapted_complex {a b d e δ V : ℝ} {l : Frame3} {c : Ninety}
    (h : Inputs a b (rawMass c) d e δ V)
    (bound : (a+3*e+2*rawMass c)^2/3 + 4*rawMass c*e - V ≤
      4*a*e + 4*(rawMass c)^2/3 + 4*Real.sqrt (a*e/3)*rawCross l c + 4*e*rawLine l c) :
    let D := b+d+R a (1/2)+outerDist l e+rawDist c
    angle l ≤ 0.014 ∧ (∑ i, 3*(target (unpack c) i)^2)=1/3 ∧
    D ≤ 0.60*budget δ (b+d) ∧ 144/145 < (1-D/2)^2 := by
  obtain ⟨m,q,v,t⟩ := all_coordinates l c
  rw [← m] at h
  rw [← m,← q,← v] at bound
  have y := adapted (l:=l) h bound
  unfold witnessDist at y
  rw [t] at y
  exact y
end MAAT.Bridge
#print axioms MAAT.Bridge.row_identities
#print axioms MAAT.Bridge.all_coordinates
#print axioms MAAT.Bridge.adapted_complex
