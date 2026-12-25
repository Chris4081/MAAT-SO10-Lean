import SupportRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- Only the 2+2 sector, prior to exterior squaring. -/
def middle (x : Input) (j : Fin 210) : Input :=
  fun l => if hits j l = 2 then x l else 0

def square (x : Input) (j : Fin 210) := maskedForm (middle x j) (allowedPairs j)

def leading (x : Input) (j l h : Fin 210) :=
  if 3 ≤ hits j l then entry x j l h else 0

theorem balance (x : Input) (j l h : Fin 210) :
    entry x j l h - entry (middle x j) j l h =
    leading x j l h + leading x j h l := by
  unfold leading
  rw [entry_swap x j h l]
  by_cases ok : hits j l + hits j h = 4
  · by_cases mid : hits j l = 2
    · have eq : hits j h = 2 := by omega
      simp [entry,middle,mid,eq]
    by_cases hi : 3 ≤ hits j l
    · simp [entry,middle,mid,hi,show ¬ 3 ≤ hits j h by omega]
    simp [entry,middle,mid,hi,show 3 ≤ hits j h by omega]
  simp [entry_support x j l h ok,entry_support (middle x j) j l h ok]

theorem sectors (x : Input) (j : Fin 210) :
    maskedForm x (allowedPairs j) - square x j =
    (∑ l, if 3 ≤ hits j l then x l • cut j (bladeForm x l) else 0) +
    (∑ l, if 3 ≤ hits j l then x l • cut j (bladeForm x l) else 0) := by
  have high (l : Fin 210) : ∑ h, leading x j l h =
      if 3 ≤ hits j l then x l • cut j (bladeForm x l) else 0 := by
    by_cases hl : 3 ≤ hits j l <;> simp [leading,hl,sum_entry]
  rw [square,←sum_blades,←sum_blades,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,balance,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun l h => leading x j h l)]
  simp_rw [high]

theorem middle_expansion (x : Input) (j : Fin 210) :
    square x j = ∑ l, if hits j l = 2 then x l • cut j (bladeForm x l) else 0 := by
  rw [square,←sum_blades]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : hits j l = 2
  · rw [if_pos hl,←sum_entry]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : hits j h = 2
    · simp [entry,middle,hl,hh]
    have bad : hits j l + hits j h ≠ 4 := by omega
    rw [entry_support _ _ _ _ bad,entry_support _ _ _ _ bad]
  rw [if_neg hl,sum_entry,show middle x j l = 0 by simp [middle,hl],zero_smul]

end Rest
#check Rest.balance
#print axioms Rest.balance
#check Rest.sectors
#print axioms Rest.sectors
#check Rest.middle_expansion
#print axioms Rest.middle_expansion
