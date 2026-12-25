import Seven.GramWitness
noncomputable section
namespace Seven
open Ten FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

open Finset
open DeletionFock16 (pair phase pair_neg10 pair_put pair_formula)
open YangOrbit (signI)
set_option maxHeartbeats 15000000
set_option maxRecDepth 11500

def matchArm (i j : Orb) (m : Fin 6) : Option (Fin 6) :=
  if i = 0 ∧ j = 1 then (![none,none,some 3,some 2,none,none] : Fin 6 → Option (Fin 6)) m
  else if i = 2 ∧ j = 3 then (![none,none,none,none,some 5,some 4] : Fin 6 → Option (Fin 6)) m
  else none

def armSign (i : Orb) : ℤ := if i=0 then 1 else -1

theorem absentArm : ∀ i j : Orb, ∀ k : Fin 6, i < j → matchArm i j k = none →
    i ∈ (arms k)ᶜ → j ∈ (arms k)ᶜ.erase i →
      ∀ l, arms l ≠ ((arms k)ᶜ.erase i).erase j := by decide +kernel

theorem presentArm : ∀ i j : Orb, ∀ k l : Fin 6, i < j → matchArm i j k = some l →
    i ∈ (arms k)ᶜ ∧ j ∈ (arms k)ᶜ.erase i ∧
    ((arms k)ᶜ.erase i).erase j = arms l ∧
    (∏ h ∈ arms k, signI h univ) * signI i (arms k)ᶜ * signI j ((arms k)ᶜ.erase i) = armSign i := by
  decide +kernel

def lookupArm : Option (Fin 6) → ℂ
  | none => 0
  | some l => amplitude l

theorem eachArm (i j : Orb) (k : Fin 6) (lt : i < j) :
    phase (arms k) * adversary (arms k) * put i (put j adversary) (arms k)ᶜ =
      armSign i * amplitude k * lookupArm (matchArm i j k) := by
  rw [armValue,put_at,put_at]
  cases h : matchArm i j k with
  | none =>
    by_cases q : i ∈ (arms k)ᶜ
    · by_cases r : j ∈ (arms k)ᶜ.erase i
      · simp [armOther _ (absentArm i j k lt h q r),lookupArm]
      · simp [r,lookupArm]
    · simp [q,lookupArm]
  | some l =>
    obtain ⟨q,r,c,d⟩ := presentArm i j k l lt h
    have sgI (u : Orb) (s : Finset Orb) : sg u s = (signI u s : ℂ) := by simp [sg,signI]
    have e := congrArg (Int.cast : ℤ → ℂ) d
    push_cast at e
    rw [if_pos q,if_pos r,c,armValue]
    simp only [phase,sgI,lookupArm]
    linear_combination amplitude k * amplitude l * e

theorem edgeArm (i j : Orb) (lt : i < j) :
    CPair.coeff adversary i j = if i=0 ∧ j=1 then -13/72 else
      if i=2 ∧ j=3 then 13/72 else 0 := by
  rw [CPair.coeff,pair_neg10,pair_put,pair_formula,armSum _ (by intro A h; simp [h])]
  simp_rw [eachArm i j _ lt]
  have sq : ((Real.sqrt (13/144):ℝ):ℂ)^2 = 13/144 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simp at sq
  by_cases a : i=0 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := a
    simp (config := {decide := true}) [matchArm,lookupArm,amplitude,armSign,Fin.sum_univ_succ]
    linear_combination -2 * sq
  by_cases b : i=2 ∧ j=3
  · obtain ⟨rfl,rfl⟩ := b
    simp (config := {decide := true}) [matchArm,lookupArm,amplitude,armSign,Fin.sum_univ_succ]
    linear_combination 2 * sq
  simp [a,b,matchArm,lookupArm]

theorem edgeCoeff (i j : Orb) :
    CPair.coeff adversary i j =
      if i=0 ∧ j=1 then -13/72 else if i=2 ∧ j=3 then 13/72 else
      if j=0 ∧ i=1 then 13/72 else if j=2 ∧ i=3 then -13/72 else 0 := by
  have flip : ∀ a b : Orb, a ≤ b → ¬(b=0 ∧ a=1) ∧ ¬(b=2 ∧ a=3) := by decide +kernel
  rcases lt_trichotomy i j with l|e|g
  · rw [edgeArm i j l,if_neg (flip i j l.le).1,if_neg (flip i j l.le).2]
  · subst j
    simp only [if_neg (flip i i le_rfl).1,if_neg (flip i i le_rfl).2]
    unfold CPair.coeff
    linear_combination (pair_neg10 (put i adversary) (put i adversary))/2
  · have neg : CPair.coeff adversary i j = -CPair.coeff adversary j i := pair_neg10 _ _
    rw [neg,edgeArm j i g,if_neg (flip j i g.le).1,if_neg (flip j i g.le).2]
    split_ifs <;> ring

end Seven
#check Seven.absentArm
#print axioms Seven.absentArm
#check Seven.presentArm
#print axioms Seven.presentArm
#check Seven.eachArm
#print axioms Seven.eachArm
#check Seven.edgeArm
#print axioms Seven.edgeArm
#check Seven.edgeCoeff
#print axioms Seven.edgeCoeff
